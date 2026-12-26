"""Run the reference programs and pass their JSON output to the Lean checker."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PYTHON = [sys.executable, "-B"]


def call(command: list[str], *, code: int = 0, expected: str = "", diagnostic: str = "") -> str:
    print(">", *command, flush=True)
    env = dict(os.environ, PYTHONUTF8="1", LEAN_NUM_THREADS="1")
    run = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                         encoding="utf-8", env=env)
    message = (run.stdout + run.stderr).strip()
    if (run.returncode != code or (expected and expected not in message.splitlines())
            or (diagnostic and diagnostic not in run.stderr)):
        raise SystemExit(f"Unexpected result ({run.returncode})\n{message}")
    if run.stderr:
        print(run.stderr.strip(), flush=True)
    return run.stdout


def generate(tmp: Path) -> Path:
    print(call(PYTHON + ["algorithm/williams.py", "--self-test"]).strip())
    call(PYTHON + ["algorithm/test_codes.py", "-v"])
    for stem in ["three", "shrink", "defect", "square-zero"]:
        inp = f"algorithm/{stem}-input.json"
        call(PYTHON + ["algorithm/verify.py", f"algorithm/{stem}-word.json", inp])
        certificate = call(PYTHON + ["algorithm/products.py", inp])
        path = tmp / f"{stem}.json"
        path.write_bytes(certificate.encode("utf-8"))
        call(PYTHON + ["algorithm/verify.py", str(path), inp])
    example = call(PYTHON + ["algorithm/codes.py", "examples/codes.json"])
    obj = json.loads(example)
    if obj["input"] != json.loads((ROOT / "examples/codes.json").read_bytes()) or not obj["word"]:
        raise SystemExit("Expected a witness for the supplied pair")
    output = tmp / "generated.json"
    output.write_bytes(example.encode("utf-8"))
    print("Reference solver, product search and certificate tests passed.", flush=True)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true", help="skip the Lean JSON wrapper")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--packages", type=Path, help="local Lake package overrides")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        word = generate(Path(d))
        if args.python_only:
            return
        lake = [args.lake]
        if args.packages:
            lake.append("--packages=" + str(args.packages.resolve(strict=True)))
        command = lake + ["env", "lean", "-DwarningAsError=true", "--run", "Checker.lean"]
        for path in [str(word), "examples/valid.json", "examples/empty.json", "examples/trivial.json"]:
            call(command + [path], expected="valid")
        call(command + ["examples/invalid.json"], code=1, expected="invalid word")
        call(command + ["examples/malformed.json"], code=2, diagnostic="invalid input:")
        print("Lean accepted four words, rejected the invalid word and diagnosed malformed input.")


if __name__ == "__main__":
    main()
