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
    ("src/natural.rt", "(i as u128) + 1", "(i as u128) + 2", "a wrong row of Pascal's triangle"),
    ("src/natural.rt", "next > 18446744073709551615", "next > 9223372036854775807", "None where the coefficient fits"),
    ("src/uni_cont.rt", "natural::add(a1, a0)", "natural::add(a1, a1)", "a modulus without the Lipschitz scale"),
    ("src/banach_fixed_point.rt", "Some((a2, t1))", "Some((a1, t1))", "the seed's scale for the count"),
    ("src/weierstrass_approx.rt", "natural::sub(p1, k)", "p1", "(1 - x)ⁿ for (1 - x)ⁿ⁻ᵏ"),
    ("src/weierstrass_approx.rt", "if t0 == 0 { t1 }", "if t0 == 1 { t1 }", "the special case at the wrong degree"),
    ("src/km_iter.rt", "rational::add(s, t0)", "rational::sub(s, t0)", "a difference for the midpoint"),
    ("src/exp_taylor.rt", "rational::from_nat(t1)", "rational::from_nat(k)", "k for k + 1"),
    ("src/picard_iter.rt", "rational::add(p0, t0)", "rational::add(p0, s)", "the slope left out"),
    ("src/newton_iter.rt", "rational::sub(s, t3)", "rational::add(s, t3)", "a step the wrong way"),
    ("src/ck_advection.rt", "rational::from_nat(t1)", "rational::from_nat(t0)", "the coefficient before the right one"),
    ("src/harmonic_trajectory.rt", "rational::sub(s.1, t2)", "rational::add(s.1, t2)", "a force of the wrong sign"),
    ("src/heat_diffusion.rt", "rational::mul(a3, t2)", "rational::mul(a3, t1)", "one neighbour left out"),
    # The crate that ties the engines to HAomega. Its claims are made stronger, or its numbers or arguments wrong.
    ("sound/src/lib.rt", "specs.IsRoot q n bound v", "specs.IsRoot q n bound (v + 1)", "the index after the right one"),
    ("sound/src/lib.rt", "specs.IsModulus j n v", "specs.IsModulus j (n + 1) v", "twice the precision that the modulus gives"),
    ("sound/src/lib.rt", "specs.Settles x0 k0 n v", "specs.Settles x0 (k0 + 1) n v", "a smaller first step than the engine is told"),
    ("sound/src/lib.rt", "specs.riemann_sqr h n }", "specs.riemann_sqr h (n + 1) }", "a sum with one more step"),
    ("sound/src/lib.rt", "run(left, here, right, r)", "run(here, left, right, r)", "two cells swapped"),
    ("sound/specs/Lib.antt", "den_pred = a.den_pred }", "den_pred = 0 }", "numbers without their denominator"),
]


TARGETS = ["//:engines.dev", "//sound:engines_sound.dev"]


def trial(crate, target):
    done = subprocess.run(
        ["nice", os.path.expanduser("~/bin/bazel"), "run", target], cwd=crate, capture_output=True, text=True
    )
    text = done.stdout + done.stderr
    error = re.search(r"^error: (.*(?:\n.*-->.*)?)", text, re.M)
    return done.returncode == 0 and "passes its trial" in text, error.group(1) if error else text[-300:]


def main():
    crate = sys.argv[1]
    for target in TARGETS:
        ok, why = trial(crate, target)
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
            ok, why = trial(crate, TARGETS[name.startswith("sound/")])
        finally:
            with open(path, "w") as f:
                f.write(text)
        bad += ok
        print(f"{'PASSES ' if ok else 'refused'} {name}: {what} [{time.time() - start:.1f} s]")
        if not ok:
            print("      " + " ".join(why.split())[:230], flush=True)
    ok, why = trial(crate, TARGETS[1])  # it depends on the other
    print("restored: " + ("passes" if ok else "FAILS " + why))
    print(f"{len(MUTANTS)} wrong changes, {bad} accepted")
    return 1 if bad or not ok else 0


if __name__ == "__main__":
    sys.exit(main())
