# PLAN

Heavy work runs on `ssh server`. Sibling repositories are read-only. Each milestone stops for review.
"Done" means: `bazel build` exits 0 with no open goals, no `proved = False` on a library, both kernels accept it, and
there are no differences in the tests.

## M0: reconnaissance (done)

`docs/SPEC.md` and this file. The trials are in `build/m0` on `server`, which Syncthing doesn't copy. They can be deleted.

Not checked in M0: axioms of the engines that depend on `QAnalysis` (Newton, symplectic, Riemann, Taylor and others),
a full `bazel build` or kernel recheck of our own Rattle code, and any timing.

## M1: three-engine pilot (done)

Built: checked rationals and dyadics, the emitter, the engines `riemann_sqr`, `symplectic_step`, `symplectic_orbit` and
`sqrt_index`, the theorems of `src/kepler.rt` and `src/roots.rt`, and the reproducible translation of the small core.
`scripts/check_all.sh` runs every check, and `docs/TRUST.md` says what the results mean.

Changed from the plan: contracts are equalities with the term's value, and AnTT checks the emitter's simplification, so no
Lean proof of it is needed (SPEC, section 4). `div` is proved for the rationals, but the emitter doesn't print it yet.

## M2: remaining engines and full soundness (done)

Built: division, binomials and ten more engines; the port of HAomega to Lean 4.35; its soundness theorem, with rationals, in
AnTT; and `crate/sound`, whose contracts are about HAomega's own evaluator and theorems. `docs/TRUST.md` says what each engine's
theorem means, and for nine of them that is only "computes this term".

Changed from the plan: the bridge covers evaluation for every term, not only the engines', and also carries over the theorems
about `uniCont`, `banachFixedPoint` and `sqrtIndex`.

Not done: a theorem that says something about Weierstrass between 0 and 1, or about the engines that have none.

## M3: benchmark (this review)

`scripts/bench.sh` times all engines in Rattle at O3, GHC at `-O2` and compiled `Tm.eval`, on one CPU and the same inputs.
`docs/BENCHMARKS.md` has the results and says which ratios compare equal work.

Not done: Haskell written by hand to share what the emitter shares, timing at a fixed clock (it needs root), and latency of
single calls.

## Decisions taken for M1

All five recommendations were accepted.

1. **Numbers.** Recommended: checked `i128` returning `Option`. Alternatives: `i64` (faster, about half the range), or
   building a verified big integer first (no size limit, much more proof work).
2. **Pilots.** Recommended: Riemann, symplectic, `sqrtApprox`, with Newton in M2. In `i128`, Newton stops after 6 steps.
3. **Core proofs.** Recommended: small core first, full `soundness` as the last step of M2.
4. **Tautological engines.** Recommended: claim only "computes this term". Optionally add real theorems in AnTT, such as
   conservation of angular momentum for the symplectic step, which HAomega proves over `Rat`.
5. **GHC.** It isn't on `server`. M1 needs it installed in the home folder with `ghcup`.
