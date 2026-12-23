"""Offline numerical companion. Run with Python 3.10 or later, assertions enabled."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
GROUPS = {
    "public": ("solver_first.py", "source.py", "single.py"),
    "lift": ("reduction/regular.py", "switchboard.py", "return_check.py"),
    "local": ("checks/check_board.py", "checks/check_weaving.py", "checks/check_inside_out.py"),
    "prefix": ("checks/check_path.py", "checks/check_prefix_filter.py", "checks/check_case_iv.py",
               "checks/check_qbase.py", "checks/check_iv_q.py", "checks/check_memory.py"),
    "rows": ("checks/check_q_rows.py",),
    "history": ("local/run.py", "release/k15_board.py", "linked.py", "predict.py"),
    "loom": ("checks/loom/replay.py",),
}
TRITS = "checks/loom/critical.bin"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compare(script, lines, expected):
    text = "\n".join(lines)
    for value in expected:
        if value not in text:
            raise ValueError(f"{script} did not report {value!r}")

def execute(name, *args):
    script = ROOT / name
    proc = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", script.name, *args],
                          cwd=script.parent, stdout=subprocess.PIPE, encoding="utf-8")
    if proc.returncode:
        sys.stdout.write(proc.stdout)
        raise SystemExit(f"{name} returned {proc.returncode}")
    return proc.stdout.splitlines()

def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10+ with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="?", default="public", choices=["all", *GROUPS, "regenerate"])
    parser.add_argument("--details", action="store_true", help="Print full script output")
    args = parser.parse_args()
    results = json.loads((ROOT / "results.json").read_bytes())
    if args.group == "regenerate":
        with tempfile.TemporaryDirectory(dir=ROOT) as scratch:
            dest = Path(scratch) / "fresh.bin"
            lines = execute("checks/loom/regenerate.py", str(dest))
            if digest(dest) != results["sha256"][TRITS] or dest.read_bytes() != (ROOT / TRITS).read_bytes():
                raise ValueError("Regenerated ternary matrix differs")
            print(*lines, sep="\n")
            print("Exact byte comparison passed.")
        return
    groups = list(GROUPS) if args.group == "all" else [args.group]
    n = 0
    for name in groups:
        for script in GROUPS[name]:
            lines = execute(script)
            checkpoints = results["checkpoints"][script]
            compare(script, lines, checkpoints)
            print(f"[OK] {script}", flush=True)
            print(*((lines if args.details else checkpoints)), sep="\n", flush=True)
            n += 1
    for name, value in results["sha256"].items():
        # The public calls themselves never consume the reference tables.
        if name in {"question.json", "K15.json"} or (name == TRITS and "loom" in groups):
            if digest(ROOT / name) != value:
                raise ValueError(f"Unexpected data in {name}")
    print(f"Verified {n} finite checks.")

if __name__ == "__main__":
    main()
