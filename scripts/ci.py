"""Select Mathlib cache targets or build one of five consecutive parts of Paper."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify

PARTS = 5
FLAGS = ["--no-cache", "--wfail", "--no-ansi"]


def partition(project: dict[str, Path]) -> list[list[list[str]]]:
    parts: list[list[list[str]]] = [[] for _ in range(PARTS)]
    count = 0
    plan = verify.chains(project)
    for chain in plan:
        parts[count * PARTS // len(project)].append(chain)
        count += len(chain)
    if not all(parts) or [c for part in parts for c in part] != plan or count != len(project):
        raise SystemExit("Invalid chain partition")
    return parts


def imports(project: dict[str, Path]) -> list[str]:
    result = set()
    for file in project.values():
        result.update(re.findall(r"^import (Mathlib\.[a-zA-Z0-9_.]+)$",
                                 file.read_text(encoding="utf-8-sig"), re.M))
    if not result:
        raise SystemExit("Missing Mathlib imports")
    return sorted(result)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    job = parser.add_mutually_exclusive_group(required=True)
    job.add_argument("--plan", action="store_true", help="show the five CI jobs")
    job.add_argument("--prepare", action="store_true", help="fetch the pinned Mathlib import closure")
    job.add_argument("--part", type=int, choices=range(1, PARTS + 1))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--packages", type=Path, help="local Lake package overrides for a build")
    args = parser.parse_args()
    modules = verify.modules()
    parts = partition(modules)
    if args.plan:
        print(f"{len(imports(modules))} direct Mathlib imports")
        for i, part in enumerate(parts, 1):
            print(f"Part {i}   {len(part):3} chains   {sum(map(len, part))} modules   "
                  f"{part[0][0]} to {part[-1][-1]}")
        return
    lake = [args.lake]
    if args.packages:
        if args.prepare:
            parser.error("Use --prepare with the lock file, without local overrides")
        lake.append("--packages=" + str(args.packages.resolve(strict=True)))

    def run(*options: str) -> None:
        subprocess.run([*lake, *options], cwd=ROOT, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS="1"))

    before = verify.hash_files(modules)
    if args.prepare:
        run("exe", "cache", "get", *imports(modules))
    else:
        part = parts[args.part - 1]
        lib = ROOT / ".lake/build/lib/lean"
        for previous in parts[:args.part-1]:
            for chain in previous:
                for name in chain:
                    if not (lib / (name.replace(".", "/") + ".olean")).is_file():
                        raise SystemExit(f"Missing previous part at {name}. Restore its build first.")
        for index, chain in enumerate(part, 1):
            print(f"Part {args.part} chain {index}/{len(part)}   {chain[-1]}", flush=True)
            run(*FLAGS, "build", chain[-1])
        if args.part == PARTS:
            run(*FLAGS, "build", *verify.TARGETS)
            run(*FLAGS, "--no-build", "build", *verify.TARGETS)
    if verify.hash_files(verify.modules()) != before:
        raise SystemExit("Lean sources or lock files changed")


if __name__ == "__main__":
    main()
