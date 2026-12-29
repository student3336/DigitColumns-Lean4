"""Lean verification and an independent, finite illustration. Python 3.9+."""
import os
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN_EXE", "lean")
src = (root / "DownVariation.lean").read_text(encoding="utf-8-sig")
if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src):
    raise SystemExit("Unexpected proof escape or declaration. Review source.")

def execute(*args):
    run = subprocess.run([lean, *args], cwd=root, capture_output=True, encoding="utf-8")
    output = run.stdout + run.stderr
    print(output, end="")
    if run.returncode or "warning:" in output or "error:" in output:
        raise SystemExit("Lean check failed.")
    return output

if "version 4.19.0," not in execute("--version"):
    raise SystemExit("Use pinned toolchain 4.19.0.")
out = execute("DownVariation.lean")
names = "exists_entry unique_entry column_law recurrence sharp recurrence_sharp column_exists"
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names.split():
    pattern = rf"'DigitColumns\.{name}' depends on axioms:\s*\[([^\]]*)\]"
    match = re.search(pattern, out)
    if match is None or not set(match[1].split(", ")).issubset(allowed):
        raise SystemExit(f"Missing or unexpected axiom report for {name}")

def variation(x, b):
    digits = []
    while x:
        x, d = divmod(x, b)
        digits.append(d)
    digits.reverse()
    return sum(max(u-v, 0) for u, v in zip(digits, digits[1:]))

rows = [[] for _ in range(8)]
for x in range(1, 5001):
    n = variation(x, 3)
    if n < len(rows) and len(rows[n]) < 3:
        rows[n].append(x)
for n, expected in [(3, (61, 555, 543)), (4, (168, 1518, 1518)), (5, (543, 4893, 4893))]:
    x = rows[n][2]
    result = x, 9*x+6, rows[n+2][2]
    if result != expected:
        raise SystemExit(f"Example mismatch: {n}, {result}")
    print(f"base 3, column 2, row {n}: entry, prediction, actual = {result}")
print("PASS: Lean accepted the file. Seven axiom reports and three examples checked.")

