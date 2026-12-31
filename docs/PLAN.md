# PLAN

Heavy work runs on `ssh server`. Sibling repositories are read-only. Each milestone stops for review.
"Done" means: `bazel build` exits 0 with no open goals, no `proved = False` on a library, both kernels accept it, and
there are no differences in the tests.

## M0: reconnaissance (done)

`docs/SPEC.md` and this file. The trials are in `build/m0` on `server`, which Syncthing doesn't copy. They can be deleted.

Not checked in M0: axioms of the engines that depend on `QAnalysis` (Newton, symplectic, Riemann, Taylor and others),
a full `bazel build` or kernel recheck of our own Rattle code, and any timing.

## M1: three-engine pilot (this review)

Built: checked rationals and dyadics, the emitter, the engines `riemann_sqr`, `symplectic_step`, `symplectic_orbit` and
`sqrt_index`, the theorems of `src/kepler.rt` and `src/roots.rt`, and the reproducible translation of the small core.
`scripts/check_all.sh` runs every check, and `docs/TRUST.md` says what the results mean.

Changed from the plan: contracts are equalities with the term's value, and AnTT checks the emitter's simplification, so no
Lean proof of it is needed (SPEC, section 4). `div` is proved for the rationals, but the emitter doesn't print it yet.

## M2: remaining engines and core proofs

- **Engines:** `uniCont`, `banachFixedPoint`, `kmExtracted`, `expTaylor`, `picardIter`, `ckAdvection`,
  `harmonicTrajectory`, `heatDiffusion`, `newtonIter`, then `weierstrassApprox`, which needs the Pascal row.
- **Proofs, in this order:** the small core (its five theorems already pass), then a 4.35 port of `Syntax`, `Extraction` and
  the engine derivations, then full `soundness` through translated Mathlib.
- **Emitter:** `qdiv`, dyadic arithmetic, and recursion at function types (Bernstein).
- **Bridge:** `specs.engine` equals the translated `Tm.eval` of the extracted term.

Main risk: the port and the Mathlib step. If they stall, the fallback is soundness for the small core, and the bridge
for evaluation only. `docs/TRUST.md` would then say so.

## M3: benchmark

Rattle at O3, GHC at `-O2` and compiled `Tm.eval`, on one pinned core, with equal inputs that fit `i128`. Report the
median and range in ns/op, and allocations. GHC uses unbounded integers and Rattle checked 128-bit ones; the table must
say so.

## Decisions taken for M1

All five recommendations were accepted.

1. **Numbers.** Recommended: checked `i128` returning `Option`. Alternatives: `i64` (faster, about half the range), or
   building a verified big integer first (no size limit, much more proof work).
2. **Pilots.** Recommended: Riemann, symplectic, `sqrtApprox`, with Newton in M2. In `i128`, Newton stops after 6 steps.
3. **Core proofs.** Recommended: small core first, full `soundness` as the last step of M2.
4. **Tautological engines.** Recommended: claim only "computes this term". Optionally add real theorems in AnTT, such as
   conservation of angular momentum for the symplectic step, which HAomega proves over `Rat`.
5. **GHC.** It isn't on `server`. M1 needs it installed in the home folder with `ghcup`.
