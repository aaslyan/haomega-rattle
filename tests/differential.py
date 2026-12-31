#!/usr/bin/env python3
"""Runs the same inputs through Lean's `Tm.eval`, the Haskell of HAomega's printer and the Rattle engines.

    differential.py LEAN_COMMAND HASKELL_PROGRAM RATTLE_PROGRAM [SEED]

The Lean and Haskell answers have to be the same text on every case. Rattle has to give that text or None, and None
exactly where `model` below, which is written from the engines' description and not from their code, finds a number
that leaves its machine type. The answers of engines that keep the angular momentum are also checked for that.
"""

import math
import random
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

TOP = 2**127 - 1


class Leaves(Exception):
    """A number doesn't fit in its type."""


def fit(n):
    if not -TOP - 1 <= n <= TOP:
        raise Leaves
    return n


# ---- What the checked operations do. A rational is (numerator, denominator less one).
def reduced(n, d):
    g = math.gcd(n, d)
    return (abs(n) // g * (1 if n >= 0 else -1), d // g - 1)


def add(a, b):
    da, db = fit(a[1] + 1), fit(b[1] + 1)
    return reduced(fit(fit(a[0] * db) + fit(b[0] * da)), fit(da * db))


def sub(a, b):
    return add(a, (fit(-b[0]), b[1]))


def mul(a, b):
    return reduced(fit(a[0] * b[0]), fit(fit(a[1] + 1) * fit(b[1] + 1)))


def div(a, b):
    if b[0] == 0:
        return (0, 0)
    n, d = reduced(fit(a[0] * fit(b[1] + 1)), fit(fit(a[1] + 1) * fit(abs(b[0]))))
    return (fit(-n), d) if b[0] < 0 else (n, d)


def less(a, b):
    return int(fit(a[0] * fit(b[1] + 1)) < fit(b[0] * fit(a[1] + 1)))


def riemann(h, n):
    s = (0, 0)
    for k in range(n):
        x = mul((k, 0), h)
        s = add(s, mul(mul(x, x), h))
    return s


def orbit(r, v, dt, kappa, n):
    for _ in range(n):
        v = tuple(add(v[i], mul(dt, mul(kappa, r[i]))) for i in (0, 1))
        r = tuple(add(r[i], mul(dt, v[i])) for i in (0, 1))
    return r + v


def root(q, n, bound):
    size = reduced(1, fit(2**n))  # made before the search, even if the bound is 0
    colour, found = 0, 0
    for k in range(bound):
        x = mul((k + 1, 0), size)
        now = less(q, mul(x, x))
        found = 0 if now == 0 else k if colour == 0 else found
        colour = now
    return 0 if colour == 0 else found


def model(name, w):
    q = [tuple(w[i : i + 2]) for i in range(0, len(w) - 1, 2)]
    if name == "riemann":
        return riemann(q[0], w[2])
    if name in ("step", "orbit"):
        parts = orbit(q[0:2], q[2:4], q[4], q[5], w[12] if name == "orbit" else 1)
        return tuple(x for part in parts for x in part)
    if name == "momentum":
        return sub(mul(q[0], q[3]), mul(q[1], q[2]))
    if name == "sqrt":
        return (root(q[0], w[2], w[3]),)
    if name == "less":
        return (less(q[0], q[1]),)
    return {"add": add, "sub": sub, "mul": mul, "div": div}[name](q[0], q[1])


def expected(case):
    try:
        return " ".join(map(str, model(*case)))
    except Leaves:
        return "None"


# ---- Inputs
def cases(rng):
    def num(bits):
        return rng.choice((-1, 1)) * rng.getrandbits(rng.randint(0, bits))

    def rat(bits):  # not always in lowest terms: the engines take any numerator and denominator
        return [num(bits), rng.getrandbits(rng.randint(0, bits))]

    def power(bits):
        return [num(bits), 2 ** rng.randint(0, bits) - 1]

    edges = [0, 1, -1, 2, TOP, TOP - 1, -TOP, -TOP - 1, 2**63, -(2**63), 2**64, 2**126]
    dens = [0, 1, 2**63 - 1, 2**64 - 1, 2**126 - 1, TOP - 1, TOP, 2**127, 2**128 - 1]
    pairs = [[a, d] for a in edges for d in dens]
    for name in ("add", "sub", "mul", "div", "less"):
        for a in pairs:
            for b in pairs:
                yield name, a + b
        for _ in range(4000):
            bits = rng.choice((4, 40, 62, 64, 100, 127))
            yield name, rat(bits) + rat(bits)
    for _ in range(1500):
        yield "riemann", rng.choice((rat, power))(rng.choice((3, 6, 12, 30))) + [rng.randint(0, 60)]
    yield "riemann", [1, 99, 100]
    for _ in range(4000):
        make, bits = rng.choice((rat, power)), rng.choice((3, 8, 12, 16, 20, 40))
        yield "step", [x for _ in range(6) for x in make(bits)]
    for _ in range(2500):
        make, bits = rng.choice((rat, power)), rng.choice((2, 3, 5, 8))
        yield "orbit", [x for _ in range(6) for x in make(bits)] + [rng.randint(0, 12)]
    for _ in range(3000):
        make, bits = rng.choice((rat, power)), rng.choice((3, 12, 30, 40, 64))
        yield "momentum", [x for _ in range(4) for x in make(bits)]
    planet = [1, 0, 0, 0, 0, 0, 1, 0, 1, 7, -1, 0]  # HAomega's own example: r = (1, 0), v = (0, 1), dt = 1/8, κ = −1
    for n in range(30):
        yield "orbit", planet + [n]
    for n in range(0, 8):
        for q in ([2, 0], [3, 0], [1, 3], [0, 0], [9, 3], [-1, 0], [49, 0], [7, 12]):
            for bound in (0, 1, 2**n, 2 ** (n + 1), 40):
                yield "sqrt", q + [n, bound]
    for n in (62, 63, 64, 125, 126, 127, 128, 200):
        for bound in (0, 1, 3):
            yield "sqrt", [2, 0, n, bound]
    for _ in range(1500):
        yield "sqrt", rat(rng.choice((4, 12, 64, 120))) + [rng.randint(0, 40), rng.randint(0, 60)]


def ask(command, text, count):
    done = subprocess.run(command, input=text, capture_output=True, text=True)
    lines = done.stdout.splitlines()
    if done.returncode or len(lines) != count:
        sys.exit(f"{command[0]}: exit {done.returncode}, {len(lines)} of {count} answers\n{done.stderr[:2000]}")
    return lines


def momentum(x, y, u, v):
    return x * v - y * u


def fractions(words):
    return [Fraction(int(words[i]), int(words[i + 1]) + 1) for i in range(0, 8, 2)]


def main():
    lean, haskell, rattle = sys.argv[1].split(), [sys.argv[2]], [sys.argv[3]]
    todo = list(cases(random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)))

    # The Rattle program reads each number as an i128, and a denominator above that as its two's complement.
    def line(case):
        return " ".join([case[0], *map(str, case[1])])

    def machine(case):
        return " ".join([case[0], *(str(x - 2**128 if x > TOP else x) for x in case[1])])

    plain = "".join(line(c) + "\n" for c in todo)
    jobs = [(lean, plain), (haskell, plain), (rattle, "".join(machine(c) + "\n" for c in todo))]
    proved = {"step": "kepler_step", "orbit": "kepler_orbit", "sqrt": "root"}
    again = [(proved[name], w) for name, w in todo if name in proved]
    with ThreadPoolExecutor() as pool:
        runs = [pool.submit(ask, command, text, len(todo)) for command, text in jobs]
        wrapped = pool.submit(ask, rattle, "".join(machine(c) + "\n" for c in again), len(again))
        from_lean, from_haskell, from_rattle = [run.result() for run in runs]
        from_wrapped = iter(wrapped.result())

    same, none, wrong = Counter(), Counter(), []
    for case, a, b, c in zip(todo, from_lean, from_haskell, from_rattle):
        name, w = case
        ok = a == b and c == expected(case) and c in (a, "None")
        if name in proved:
            ok = ok and next(from_wrapped) == c
        if ok and c != "None" and name in ("step", "orbit"):
            ok = momentum(*fractions(w)) == momentum(*fractions(c.split()))
        (none if c == "None" else same)[name] += 1
        if not ok:
            wrong.append((line(case), a, b, c, expected(case)))
    print(f"{'engine':10}{'same as Lean and Haskell':>26}{'None, as expected':>20}")
    for name in dict.fromkeys(name for name, _ in todo):
        print(f"{name:10}{same[name]:26}{none[name]:20}")
        if not same[name] or not none[name]:
            sys.exit(f"{name}: the cases don't cover both outcomes")
    for case, a, b, c, d in wrong[:10]:
        print(f"WRONG {case}\n  lean {a}\n  haskell {b}\n  rattle {c}\n  expected {d}")
    print(f"{len(todo)} cases, {len(wrong)} wrong")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
