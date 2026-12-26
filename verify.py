"""Run Lake and the manuscript checks, one project dependency chain at a time."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
TARGETS = ["SSE", "SSEID", "Binding", "Paper"]
AUDITS = ["Audit.lean", "CertificateExamples.lean", "PeriodExamples.lean", "GeneratorExamples.lean", "TraceExamples.lean", "VerifyManuscript.lean", "Statements.lean"]


def modules() -> dict[str, Path]:
    paths = [ROOT / (name + ".lean") for name in TARGETS]
    for folder in ["Definitions", "Solutions", "Paper"]:
        paths.extend(sorted((ROOT / folder).glob("*.lean")))
    return {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in paths}


def chains(project: dict[str, Path]) -> list[list[str]]:
    """Each new module of a chain directly imports the previous one."""
    imports: dict[str, list[str]] = {}
    for name, path in project.items():
        deps = re.findall(r"^import (\S+)", path.read_text(encoding="utf-8-sig"), re.M)
        imports[name] = [n for n in deps if n in project]

    done: set[str] = set()
    active: set[str] = set()
    parts: list[list[str]] = []

    def visit(name: str) -> None:
        if name in done:
            return
        if name in active:
            raise RuntimeError("Import cycle at " + name)
        active.add(name)
        for parent in imports[name]:
            visit(parent)
        active.remove(name)
        if parts and len(parts[-1]) < 36 and parts[-1][-1] in imports[name]:
            parts[-1].append(name)
        else:
            parts.append([name])
        done.add(name)

    visit("Paper")
    missing = set(project) - done
    if missing:
        raise RuntimeError("Unreachable from Paper: " + ", ".join(sorted(missing)))
    return parts


def hash_files(project: dict[str, Path]) -> dict[str, str]:
    names = AUDITS + ["ReplayManuscript.lean", "TraceResult.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]
    paths = list(project.values()) + [ROOT / name for name in names]
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in paths}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="display dependency chains only")
    mode.add_argument("--check-built", action="store_true", help="fail if Lake needs a rebuild")
    parser.add_argument("--lake", default="lake", help="Lake executable for the pinned toolchain")
    parser.add_argument("--packages", type=Path, help="optional local Lake package overrides")
    args = parser.parse_args()

    project = modules()
    plan = chains(project)
    print(f"{len(project)} project modules in {len(plan)} chains.", flush=True)
    if args.plan:
        for i, part in enumerate(plan, 1):
            print(i, len(part), part[0], part[-1])
        return
    before = hash_files(project)
    lake = [args.lake]
    if args.packages:
        lake.append("--packages=" + str(args.packages.resolve(strict=True)))
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"

    def call(*options: str) -> None:
        print(">", *lake, *options, flush=True)
        subprocess.run([*lake, *options], cwd=ROOT, env=env, check=True)

    flags = ["--no-cache", "--wfail", "--no-ansi"]
    if not args.check_built:
        for i, part in enumerate(plan, 1):
            print(f"Chain {i}/{len(plan)}", flush=True)
            call(*flags, "build", part[-1])
        call(*flags, "build", *TARGETS)
    call(*flags, "--no-build", "build", *TARGETS)
    call("env", "lean", "-DwarningAsError=true", "--run", "ReplayManuscript.lean")
    call("env", "lean", "-DwarningAsError=true", "--run", "TraceResult.lean")
    for name in AUDITS:
        call("env", "lean", "-DwarningAsError=true", name)
    if hash_files(modules()) != before:
        raise RuntimeError("Some project files changed during verification")
    print(f"Lake, kernel replay and {len(AUDITS)} Lean checks completed.", flush=True)


if __name__ == "__main__":
    main()
