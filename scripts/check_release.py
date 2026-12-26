"""Check the release, including the manuscript index, without external Python packages."""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify  # shares the project's dependency graph

STEM = "pdf/sse-decidability-identification"
STATEMENTS = {"theorem": "Theorem", "lemma": "Lemma", "prop": "Proposition",
              "cor": "Corollary", "example": "Example", "remark": "Remark"}
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def need(test: object, message: str) -> None:
    if not test:
        raise SystemExit(message)


def text(name: str) -> str:
    return (ROOT / name).read_text(encoding="utf-8-sig")


@lru_cache(None)
def lines(name: str) -> list[str]:
    return text(name).splitlines()


def digest(name: str) -> str:
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def inventory() -> set[str]:
    names: set[str] = set()
    for row in text("SHA256SUMS").splitlines():
        sha, sep, name = row.partition("  ")
        p = PurePosixPath(name)
        need(sep and re.fullmatch("[0-9a-f]{64}", sha) and p.parts and not p.is_absolute()
             and ".." not in p.parts and ":" not in name and "\\" not in name
             and p.as_posix() == name and name not in names, f"Invalid checksum row: {row}")
        file = ROOT / p
        need(file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(ROOT),
             f"Missing file or external path: {name}")
        need(digest(name) == sha, f"SHA-256 mismatch: {name}")
        names.add(name)
    need(len(names) == len({n.casefold() for n in names}), "Case-insensitive path collision")
    print(f"SHA-256 verified for {len(names)} files.", flush=True)
    return names


def pins(packages: Path | None) -> None:
    need(text("lean-toolchain").strip() == TOOLCHAIN, "Unexpected Lean toolchain")
    entries = json.loads(text("lake-manifest.json"))["packages"]
    locked = {p["name"]: p for p in entries}
    need(len(entries) == len(locked) == 9 and locked["mathlib"]["rev"] == MATHLIB,
         "Expected the nine locked packages")
    need(f'rev = "{MATHLIB}"' in text("lakefile.toml"), "Wrong Mathlib version in lakefile")
    for name, p in locked.items():
        need(p["type"] == "git" and p["url"].startswith("https://github.com/")
             and re.fullmatch("[0-9a-f]{40}", p["rev"]), f"Unpinned package: {name}")
        if packages is None:
            continue
        repo = packages / name

        def git(*args: str) -> str:
            return subprocess.check_output(["git", "--no-optional-locks", "-C", str(repo), *args],
                                           encoding="utf-8").strip()

        need(git("rev-parse", "HEAD") == p["rev"], f"Unexpected checkout of {name}")
        files = ["*.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
        need(not git("diff", "--name-only", "HEAD", "--", *files)
             and not git("ls-files", "--others", "--exclude-standard", "--", *files),
             f"Modified Lean package: {name}")
    print(f"Pinned {TOOLCHAIN}, Mathlib {MATHLIB} and eight other packages."
          + (" Checked Git revisions and Lean sources." if packages else ""), flush=True)


def project(names: set[str] | None) -> None:
    modules = verify.modules()
    chains = verify.chains(modules)
    need(len(modules) == 2936 and sum(map(len, chains)) == 2936,
         "Expected exactly 2,936 modules reachable from Paper")
    files = {p.relative_to(ROOT).as_posix() for p in modules.values()}
    files.update(verify.AUDITS + ["Checker.lean", "ReplayManuscript.lean", "TraceResult.lean"])
    actual = {p.name for p in ROOT.glob("*.lean")}
    for folder in ("Paper", "Solutions", "Definitions"):
        actual.update(p.relative_to(ROOT).as_posix() for p in (ROOT / folder).rglob("*.lean"))
    need(actual == files, f"Unexpected or missing sources: {actual ^ files}")
    if names is not None:
        need({n for n in names if n.endswith(".lean")} == files, "Lean file inventory mismatch")
    for name in sorted(files):
        src = text(name)
        for mod in re.findall(r"^import (\S+)", src, re.M):
            need(mod in modules or mod.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"},
                 f"Unexpected import {mod} in {name}")
        # A supplemental source lint. The transitive axiom test and kernel replay run in Lean.
        body = re.sub(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', "", src, flags=re.S)
        need(not re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|skipKernelTC)\b", body),
             f"Review proof integrity in {name}")
    print(f"Checked {len(files)} Lean files. Paper reaches all {len(modules)} library modules.",
          flush=True)


def dataset() -> dict:
    html = text("ProofGuide.html")
    for suffix in (".tex", ".pdf"):
        need(f'const root="{STEM}"' in html and (ROOT / (STEM + suffix)).is_file(),
             "Guide links point outside the project")
    marker = '<script type="application/json" id="dataset">'
    need(html.count(marker) == 1, "Proof guide data missing")
    data = json.loads(html.split(marker, 1)[1].split("</script>", 1)[0])
    need(data["lean"] == TOOLCHAIN.split(":")[1] and data["tex"] == digest(STEM + ".tex")
         and data["pdf"] == digest(STEM + ".pdf"), "Guide and manuscript versions differ")
    return data


def coverage(data: dict) -> None:
    tex = lines(STEM + ".tex")
    statements = lines("Statements.lean")
    expected = [l[7:] for l in statements if l.startswith("#check ")]
    cards, items = data["cards"], data["items"]
    names = [d["name"] for d in items]
    need(names == list(dict.fromkeys(expected)) and len(names) == 3326, "Declaration list mismatch")
    need(len({c["id"] for c in cards}) == len(cards), "Repeated guide identifier")
    need({i for c in cards for i in c["items"]} == set(range(len(names))), "Missing declaration")
    for d in items:
        file = d["file"]
        need(file in {"Binding.lean", "SSE.lean", "SSEID.lean", "Paper.lean"} or
             re.fullmatch(r"(?:Paper|Definitions|Solutions)/[A-Za-z0-9_]+\.lean", file),
             f"Unexpected source {file}")
        span = "\n".join(lines(file)[d["start"] - 1:d["end"]])
        need(d["src"] == span and d["decl"].startswith(d["name"]), f"Stale excerpt: {d['name']}")

    location: dict[int, str] = {}
    section = number = 0
    for i, s in enumerate(tex, start=1):
        if s.startswith(r"\section{"):
            section += 1
            number = 0
        for env in re.findall(r"\\begin\{(\w+)\}", s):
            if env in STATEMENTS:
                number += 1
                location[i] = f"{STATEMENTS[env]} {section}.{number}"
            if env in ("equation", "align"):
                location[i] = "equation"
    counts = Counter(c["kind"] for c in cards)
    need(section == 22 and counts == {"statement": 77, "equation": 97, "argument": 87},
         "Section or guide counts differ from this edition")
    concordance = text("Concordance.md")
    formulas = text("Formulas.md")
    for c in cards:
        i, k, head = c["line"], c["kind"], c["head"]
        need(1 <= c["check"] <= len(statements) and c["items"], f"Unmapped group: {head}")
        if k == "argument":
            continue
        snippet = c["tex"].strip()
        need(snippet in "\n".join(tex[i-1:i+len(snippet.splitlines())])
             and "\\label{" + c["label"] + "}" in snippet, f"Wrong TeX source: {head}")
        if k == "statement":
            need(location.pop(i, None) == head, f"Wrong statement number: {head}")
            need(statements[c["check"] - 1].startswith("-- " + head + " |"),
                 f"Wrong statement group: {head}")
            start = c["check"]
            group = []
            while start < len(statements) and statements[start].startswith("#check "):
                group.append(statements[start][7:].strip())
                start += 1
            need(set(group) == {items[j]["name"] for j in c["items"]},
                 f"Wrong Lean declarations: {head}")
            need('id="claim-' + c["id"][1:].replace(".", "-") + '"' in concordance
                 and any(items[j]["kind"] == "thm" for j in c["items"]), f"Missing theorem: {head}")
            need(c["status"] == ("conditional" if head == "Theorem 22.1" else "direct"),
                 f"Review scope: {head}")
        else:
            tag = "\\label{" + c["label"] + "}"
            target = i + snippet[:snippet.index(tag)].count("\n")
            need(location.pop(i, None) == "equation" and
                 f'### [({c["id"][1:]})]({STEM}.tex#L{target})' in formulas,
                 f"Wrong equation link: {head}")
    need(not location, f"Unmapped TeX locations: {location}")
    print(f"Matched 77 statements, 97 equations, 87 supporting entries and {len(items):,} excerpts.",
          flush=True)


def compare(data: dict, path: Path) -> None:
    out = path.read_text(encoding="utf-8-sig").strip()
    blocks = re.split(r"(?m)^(?=(?:SSEID|Williams|Binding|_root_|solution))", out)
    expected = [l[7:] for l in lines("Statements.lean") if l.startswith("#check ")]
    types = {d["name"]: d["decl"] for d in data["items"]}
    need(not blocks[0] and len(blocks) == 1 + len(expected), "Unexpected Lean statement output")
    for name, actual in zip(expected, blocks[1:], strict=True):
        need(actual.strip() == types[name].strip(), f"Printed type mismatch: {name}")
    print(f"All {len(expected):,} type displays agree with the guide.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checksums", action="store_true", help="also require the exact release files")
    parser.add_argument("--packages-dir", type=Path, help="check each Git checkout against the lock file")
    parser.add_argument("--types", type=Path, help="compare Lean's UTF-8 Statements.lean output")
    options = parser.parse_args()
    names = inventory() if options.checksums else None
    pins(options.packages_dir)
    project(names)
    data = dataset()
    coverage(data)
    if options.types:
        compare(data, options.types)


if __name__ == "__main__":
    main()
