#!/usr/bin/env python3
"""On the server: makes one wrong change at a time to a copy of the crate, and checks that its proofs are refused.

    mutants.py CRATE_FOLDER      (build/crate, as scripts/dev.sh leaves it)

First the unchanged crate has to pass the same trial, so that a refusal means something.
"""

import os
import re
import subprocess
import sys
import time

MUTANTS = [
    # file, text, replacement, what is wrong
    ("src/riemann_sqr.rt", "rational::mul(t1, p0)", "rational::mul(t0, p0)", "x h, not x² h"),
    ("src/riemann_sqr.rt", "while k < n", "while k + 1 < n", "one step too few"),
    ("src/riemann_sqr.rt", "rational::add(s, t2)", "rational::sub(s, t2)", "a sum with the wrong sign"),
    ("src/symplectic_step.rt", "rational::mul(a2, t2)", "rational::mul(a2, a1.0)", "explicit Euler: the old velocity"),
    ("src/symplectic_step.rt", "((t4, t9), (t2, t7))", "((t4, t9), (t7, t2))", "the velocity's parts swapped"),
    ("src/symplectic_orbit.rt", "rational::mul(p0, t7)", "rational::mul(p0, s.3)", "explicit Euler in one coordinate"),
    ("src/symplectic_orbit.rt", "        s = next;", "        s = if k == 7 { s } else { next };", "one step skipped"),
    ("src/sqrt_index.rt", "if t3 == 0 { 0 }", "if t3 == 1 { 0 }", "the test's sense turned"),
    ("src/sqrt_index.rt", "{ k } else { s.1 }", "{ t0 } else { s.1 }", "the index after the right one"),
    ("src/rational.rt", "    if x < y { Some(1) }", "    if x <= y { Some(1) }", "≤ for <"),
    ("src/rational.rt", "let Some(n) = x.checked_add(y) else { return None; };", "let n = x.wrapping_add(y);", "overflow wraps"),
    ("src/rational.rt", "if b.num < 0 { neg(q) }", "if b.num < 0 { Some(q) }", "a quotient without its sign"),
    ("src/dyadic.rt", "a.exp > 126", "a.exp > 125", "None where the number fits"),
    ("src/symplectic_step.rt", "Some(((t4, t9), (t2, t7)))", "None", "never an answer"),
    ("src/kepler.rt", "symplectic_step::run(r, v, dt, kappa)", "symplectic_step::run(v, r, dt, kappa)", "arguments swapped"),
    ("src/roots.rt", "sqrt_index::run(q, n, bound)", "sqrt_index::run(q, n, bound / 2)", "half of the range searched"),
    ("specs/Momentum.antt", "sub (mul r.0 v.1) (mul r.1 v.0)", "sub (mul r.0 v.1) (mul r.0 v.0)", "x vy - x vx, which isn't conserved"),
    ("src/roots.rt", "specs.IsAbove n (k + 1) q", "specs.IsAbove n k q", "a claim stronger than the truth"),
]


def trial(crate):
    done = subprocess.run(
        ["nice", os.path.expanduser("~/bin/bazel"), "run", "//:engines.dev"], cwd=crate, capture_output=True, text=True
    )
    text = done.stdout + done.stderr
    error = re.search(r"^error: (.*(?:\n.*-->.*)?)", text, re.M)
    return done.returncode == 0 and "passes its trial" in text, error.group(1) if error else text[-300:]


def main():
    crate = sys.argv[1]
    ok, why = trial(crate)
    if not ok:
        sys.exit(f"the unchanged crate fails: {why}")
    print("unchanged: passes", flush=True)
    bad = 0
    for name, old, new, what in MUTANTS:
        path = os.path.join(crate, name)
        with open(path) as f:
            text = f.read()
        if text.count(old) < 1:
            sys.exit(f"{name} has no {old!r}")
        try:
            with open(path, "w") as f:
                f.write(text.replace(old, new, 1))
            start = time.time()
            ok, why = trial(crate)
        finally:
            with open(path, "w") as f:
                f.write(text)
        bad += ok
        print(f"{'PASSES ' if ok else 'refused'} {name}: {what} [{time.time() - start:.1f} s]")
        if not ok:
            print("      " + " ".join(why.split())[:230], flush=True)
    ok, why = trial(crate)
    print("restored: " + ("passes" if ok else "FAILS " + why))
    print(f"{len(MUTANTS)} wrong changes, {bad} accepted")
    return 1 if bad or not ok else 0


if __name__ == "__main__":
    sys.exit(main())
