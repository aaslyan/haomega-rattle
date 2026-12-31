#!/usr/bin/env python3
"""How many fractions one call reduces to lowest terms, in Rattle and in GHC's program.

    reductions.py RATTLE_MODEL_CASES_FOLDER HASKELL_PROGRAM

This is most of the engines' work. For Rattle it is the count of the Python model in tests/differential.py, which makes the same
operations as the code, apart from a constant that some engines make before their loop. For GHC, gdb counts the calls of `qOf` in a
program that is compiled at -O2 like the timed one, but with `qOf` kept as a function of its own.
"""
import os
import re
import subprocess
import sys

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)) + "/../tests"]
import bench  # noqa: E402
import differential  # noqa: E402

folder, program = sys.argv[1:]
count, reduced = 0, differential.reduced


def counted(n, d):
    global count
    count += 1
    return reduced(n, d)


differential.reduced = counted
names = [line.split()[-1] for line in subprocess.run(["nm", program], capture_output=True, text=True).stdout.splitlines()]
symbol = next(name for name in names if name.endswith("Pilots_zdwqOf_info"))
print("| Engine | Work | Rattle | GHC |\n|---|---|---:|---:|")
for label, (name, what, _) in bench.WORK.items():
    if name == "nothing":
        continue
    file = f"{folder}/{label.replace(', ', '-')}.cases"
    with open(file) as f:
        cases = [list(map(int, line.split())) for line in f]
    count = 0
    for case in cases:
        differential.model(name, case)
    commands = [f"break *&{symbol}", "ignore 1 1000000000", "run", "info breakpoints"]
    words = ["gdb", "-q", "-batch", *(w for c in commands for w in ("-ex", c)), "--args", program, "print", name, file]
    text = subprocess.run(words, capture_output=True, text=True).stdout
    if "exited normally" not in text or "Breakpoint 1" not in text:
        sys.exit(f"{label}: gdb didn't count")
    hits = re.search(r"already hit (\d+) time", text)
    print(f"| `{label.split(',')[0]}` | {what} | {count / len(cases):.0f} | {(int(hits[1]) if hits else 0) / len(cases):.0f} |")
