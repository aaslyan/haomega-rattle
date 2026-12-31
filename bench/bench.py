#!/usr/bin/env python3
"""Times the engines in Rattle, GHC's Haskell and compiled Lean on the same work.

    bench.py RATTLE HASKELL LEAN OUTPUT_FOLDER [--rounds N] [--cpu N]

First every program has to give the answers of the Python model in tests/differential.py, as text. Then it runs rounds. In a
round each piece of work runs in each program, as a process of its own on one CPU, and the order of the programs changes from
round to round. Each process warms up for WARMUP_NS, since the CPU's clock is slow at first, and doubles its number of passes
over the work's cases until a sample takes SAMPLE_NS. Then it takes its SAMPLES. It keeps a checksum of the answers of all its calls. The checksum is an affine function of the sum so far, so
this can compute from the model's answers what it has to be, and it does so for every process.
"""
import argparse
import json
import os
import random
import re
import statistics
import subprocess
import sys
import tempfile
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, f"{ROOT}/tests")
from differential import expected  # noqa: E402

CASES, SAMPLE_NS, WARMUP_NS = 32, 1_000_000, 100_000_000
SAMPLES = {"rattle": 20, "ghc": 20, "lean": 5}  # in one process
FACTOR, MASK = 6364136223846793005, 2**64 - 1

# ---- The work: for each name the engine, what it computes, and 32 cases
rng = random.Random(3)


def rat(low, high, dens):
    """A rational in lowest terms between two bounds, as numerator and denominator less one."""
    d = rng.choice(dens)
    f = Fraction(rng.randint(low * d, high * d), d)
    return [f.numerator, f.denominator - 1]


HALVES, SMALL = (2, 4, 8, 16), tuple(range(1, 17))
WORK = {
    # The harness alone: it adds one of the inputs to the checksum.
    "nothing": ("nothing", "the harness without an engine", lambda: rat(-9, 9, SMALL)),
    "riemann_sqr": ("riemann", "100 steps, h = a/16", lambda: [rng.randrange(1, 32, 2), 15, 100]),
    "symplectic_step": ("step", "1 step", lambda: rat(-9, 9, SMALL) + rat(-9, 9, SMALL) + rat(-9, 9, SMALL) + rat(-9, 9, SMALL) + [1, rng.randint(7, 15)] + [-1, 0]),
    "symplectic_orbit": ("orbit", "8 steps, dt = 1/8", lambda: rat(-4, 4, (1, 2)) + rat(-4, 4, (1, 2)) + rat(-4, 4, (1, 2)) + rat(-4, 4, (1, 2)) + [1, 7, -1, 0, 8]),
    "sqrt_index": ("sqrt", "6 bits, scan of 128", lambda: rat(1, 3, SMALL) + [6, 128]),
    "uni_cont": ("uni_cont", "one addition", lambda: [rng.randrange(1000), rng.randrange(1000)]),
    "banach_fixed_point": ("banach", "50 steps", lambda: rat(-9, 9, HALVES) + [3, 50]),
    "weierstrass_approx, 4": ("weierstrass", "degree 4", lambda: [2, 2] + rat(0, 1, HALVES)),
    "weierstrass_approx, 12": ("weierstrass", "degree 12", lambda: [4, 8] + rat(0, 1, (2, 4, 8))),
    "km_iter": ("km", "100 steps", lambda: rat(-9, 9, SMALL) + [100]),
    "exp_taylor": ("taylor", "12 terms", lambda: [12] + rat(-1, 1, (1, 2, 3, 4))),
    "picard_iter": ("picard", "50 steps", lambda: rat(-9, 9, HALVES) + [50]),
    "newton_iter": ("newton", "4 steps", lambda: [rng.randint(2, 9), 0, rng.randint(1, 4), 0, 4]),
    "ck_advection": ("ck", "one coefficient", lambda: [rng.randrange(1000), rng.randrange(1000)]),
    "harmonic_trajectory": ("harmonic", "20 steps, dt = 1/4", lambda: rat(-4, 4, (1, 2)) + rat(-4, 4, (1, 2)) + [1, 3, 20]),
    "heat_diffusion": ("heat", "1 step", lambda: rat(-9, 9, SMALL) + rat(-9, 9, SMALL) + rat(-9, 9, SMALL) + [1, 3]),
}
# HAomega's evaluator takes a time that is exponential in the degree. See the table by degree.
NOT_IN_LEAN = {"weierstrass_approx, 12"}
LEAN_DEGREE = 6  # the last degree at which Lean is timed
WHOLE_FIRST = {"uni_cont": 1, "sqrt": 1, "banach": 1, "weierstrass": 1}


def checksum_parts(name, line):
    """What an answer adds to the checksum, in order."""
    n = list(map(int, line.split()))
    first = WHOLE_FIRST.get(name, 0)
    return n[:first] + [x + i % 2 for i, x in enumerate(n[first:])]  # a denominator is printed less one


def after(name, answers, total):
    """The checksum after `total` passes over cases with these answers."""
    a, b = 1, 0
    for line in answers:
        for x in checksum_parts(name, line):
            a, b = a * FACTOR & MASK, (b * FACTOR + x) & MASK
    sum_ = 0
    ra, rb = 1, 0
    while total:
        if total & 1:
            ra, rb = ra * a & MASK, (rb * a + b) & MASK
        a, b = a * a & MASK, (b * a + b) & MASK
        total >>= 1
    return (ra * sum_ + rb) & MASK


def run(words, cpu):
    """The output of a process on one CPU, and its largest resident size in KiB. Linux counts what a process was before
    `exec` too, so it is started by GNU time, which is small, and not from here."""
    with tempfile.NamedTemporaryFile("r") as size:
        done = subprocess.run(
            ["taskset", "-c", str(cpu), "/usr/bin/time", "-f", "%M", "-o", size.name, *words], stdout=subprocess.PIPE, text=True
        )
        if done.returncode:
            sys.exit(f"{' '.join(words)} failed")
        return done.stdout.split("\n")[:-1], int(size.read())


def allocator_calls(program, name, file):
    """How often the Rattle program calls its allocator in a short run and in a long one, and the calls of the engine in each."""
    symbols = [line.split(" ", 2) for line in subprocess.run(["nm", program], capture_output=True, text=True).stdout.splitlines()]
    entry = int(re.search(r"Entry point address: *0x(\w+)", subprocess.run(["readelf", "-hW", program], capture_output=True, text=True).stdout)[1], 16)
    places = [int(a, 16) - entry for a, kind, symbol in symbols if kind in "Tt" and re.search(r"::(re)?allocate(_zeroed)?$", symbol)]
    script = ["set pagination off", "starti", "set $base = $pc"]
    for k, place in enumerate(places):
        script += [f"break *($base + ({place}))", f"ignore {k + 1} 1000000000"]
    script += ["continue", "info breakpoints"]
    found = []
    for enough in (20_000, 20_000_000):
        words = ["gdb", "-q", "-batch", *(w for line in script for w in ("-ex", line)), "--args", program, "time", name, file, "3", str(enough), "0"]
        text = subprocess.run(words, capture_output=True, text=True).stdout
        calls = sum(map(int, re.findall(r"already hit (\d+) time", text)))
        found.append((calls, int(re.search(r"^passes \d+ (\d+)", text, re.M)[1]) * CASES))
    return found


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("programs", nargs=3)
    parser.add_argument("out")
    parser.add_argument("--rounds", type=int, default=15)
    parser.add_argument("--cpu", type=int, default=2)
    options = parser.parse_args()
    programs = dict(zip(("rattle", "ghc", "lean"), options.programs))
    os.makedirs(options.out, exist_ok=True)

    answers, files = {}, {}
    for label, (name, _, make) in WORK.items():
        cases = [make() for _ in range(CASES)]
        files[label] = f"{options.out}/{label.replace(', ', '-')}.cases"
        with open(files[label], "w") as f:
            f.writelines(" ".join(map(str, case)) + "\n" for case in cases)
        answers[label] = [f"{c[0]} {c[1]}" for c in cases] if name == "nothing" else [expected((name, c)) for c in cases]
        if "None" in answers[label]:
            sys.exit(f"{label}: an answer doesn't fit: {cases[answers[label].index('None')]}")
        for program, path in programs.items():
            if program == "lean" and label in NOT_IN_LEAN:
                continue
            found, _ = run([path, "print", name, files[label]], options.cpu)
            if found != answers[label]:
                sys.exit(f"{label}: {program} answers {found[:2]}, and the model {answers[label][:2]}")
    print(f"{len(WORK) - 1} pieces of work, {CASES} cases each: every program gives the model's answers", flush=True)

    # What GHC allocates, in bytes, and Lean, in objects. No clock runs here.
    allocated = {}
    for label, (name, _, _) in WORK.items():
        for program, passes, more in (("ghc", 100, ["+RTS", "-T"]), ("lean", 3, [])):
            if program == "lean" and label in NOT_IN_LEAN:
                continue
            (line,), _ = run([programs[program], "count", name, files[label], str(passes), *more], options.cpu)
            count, sum_ = map(int, line.split())
            if sum_ != after(name, answers[label], passes):
                sys.exit(f"{label}: {program} has a wrong checksum")
            allocated[label, program] = count / passes / CASES

    # Whether an engine in Rattle allocates: then a longer run would call the allocator more often.
    for label, (name, _, _) in WORK.items():
        (few, short), (many, long) = allocator_calls(programs["rattle"], name, files[label])
        if few == 0 or long < 2 * short:
            sys.exit(f"{label}: the allocator's calls can't be counted: {few} in {short} calls, {many} in {long}")
        allocated[label, "rattle"] = (many - few) / (long - short)

    times = {(label, program): [] for label in WORK for program in programs}  # for each round, its samples
    sizes = {key: 0 for key in times}
    order = list(programs)
    for round_ in range(options.rounds):
        for label, (name, _, _) in WORK.items():
            for program in order[round_ % 3 :] + order[: round_ % 3]:
                if program == "lean" and label in NOT_IN_LEAN:
                    continue
                lines, size = run([programs[program], "time", name, files[label], str(SAMPLES[program]), str(SAMPLE_NS), str(WARMUP_NS)], options.cpu)
                passes, total = map(int, lines[0].split()[1:])
                if int(lines[1].split()[1]) != after(name, answers[label], total):
                    sys.exit(f"{label}: {program} has a wrong checksum")
                times[label, program].append([int(t) / passes / CASES for t in lines[2:]])
                sizes[label, program] = max(sizes[label, program], size)
    print(f"{options.rounds} rounds: every checksum is right\n")

    rows = []
    for label, (_, what, _) in WORK.items():
        row = {"work": label, "what": what}
        middles = {}
        for program in programs:
            if not times[label, program]:
                row[program] = None
                continue
            all_ = sorted(t for samples in times[label, program] for t in samples)
            middles[program] = [statistics.median(samples) for samples in times[label, program]]
            row[program] = {
                "median": statistics.median(all_),
                "p95": all_[len(all_) * 95 // 100],
                "rss_kib": sizes[label, program],
                "allocated": allocated.get((label, program), None),
            }
        for program in ("ghc", "lean"):
            if not row[program]:
                continue
            ratios = [x / r for x, r in zip(middles[program], middles["rattle"])]
            row[program]["over_rattle"] = [statistics.median(ratios), min(ratios), max(ratios)]
        rows.append(row)
    with open(f"{options.out}/results.json", "w") as f:
        json.dump(rows, f, indent=1)

    def ns(x):
        return f"{x:,.1f}" if x < 100 else f"{x:,.0f}"

    def times_(r):
        return f"{r:.2f}" if r < 10 else f"{r:,.0f}"

    def cell(r, program, make):
        return make(r[program]) if r[program] else "–"

    print("| Engine | Work | Rattle ns | GHC ns | Lean ns | GHC / Rattle | Lean / Rattle |")
    print("|---|---|---:|---:|---:|---:|---:|")
    for r in rows:
        cells = [cell(r, p, lambda x: f"{ns(x['median'])} ({ns(x['p95'])})") for p in programs]
        for p in ("ghc", "lean"):
            ratio = cell(r, p, lambda x: "{} [{}–{}]".format(*map(times_, x["over_rattle"])))
            cells.append("" if r["work"] == "nothing" else ratio)
        print(f"| `{r['work'].split(',')[0]}` | {r['what']} | " + " | ".join(cells) + " |")
    print("\n| Engine | Work | Rattle allocations | GHC bytes | Lean objects | Rattle MiB | GHC MiB | Lean MiB |")
    print("|---|---|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        cells = [cell(r, p, lambda x: f"{x['allocated']:,.0f}") for p in programs]
        cells += [cell(r, p, lambda x: f"{x['rss_kib'] / 1024:.1f}") for p in programs]
        print(f"| `{r['work'].split(',')[0]}` | {r['what']} | " + " | ".join(cells) + " |")

    # One input, 1/2, and one process for each cell.
    print("\n| Degree | Rattle ns | GHC ns | Lean ns |")
    print("|---:|---:|---:|---:|")
    for degree in (1, 2, 3, 4, 5, 6, 8, 10, 12, 14):
        file = f"{options.out}/degree.cases"
        with open(file, "w") as f:
            f.write(f"0 {degree} 1 1\n")
        cells = []
        for program in programs:
            if program == "lean" and degree > LEAN_DEGREE:
                cells.append("–")
                continue
            lines, _ = run([programs[program], "time", "weierstrass", file, "5", str(SAMPLE_NS), str(WARMUP_NS)], options.cpu)
            passes, total = map(int, lines[0].split()[1:])
            if int(lines[1].split()[1]) != after("weierstrass", [expected(("weierstrass", [0, degree, 1, 1]))], total):
                sys.exit(f"degree {degree}: {program} has a wrong checksum")
            cells.append(ns(statistics.median(int(t) / passes for t in lines[2:])))
        print(f"| {degree} | " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main()
