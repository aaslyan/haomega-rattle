# TRUST: what is proved, and what that rests on

Status: M3, 2026-12-30. The code and theorems are those of M2. `scripts/check_all.sh` repeats every check named here.

There are two Rattle crates. `engines` has the code, and contracts that use no axioms. `engines_sound` (`crate/sound`) calls
the same code and has contracts about HAomega's own terms and theorems, translated from Lean. Those use axioms.

"The code" is the MIR of these crates, not machine code (section 5). Every function has `#![total]`: it ends, and it doesn't
panic or overflow. No library function is marked unproved.

## 1. What is proved about every engine

Each engine answers `Some v` or `None`:

- **`Some v`:** `v` is exactly the value of the engine's System T term, with the same numerator and denominator.
- **`None`:** some number on the way, in the order in which the code computes, doesn't fit its type (`i128`, or `u64`
  for counters). The contract is an equality, so the code can't answer `None` in any other case. An exact answer may exist
  and even be small.

In `engines` the term and its evaluator are the ones in `specs/`. In `engines_sound` they are HAomega's own, translated:
`v` is what `Tm.eval` gives the term.

## 2. What is proved beyond "computes this term"

| Engine | Where the term comes from | Proved beyond that |
|---|---|---|
| `sqrt_index` | Extracted from `sqrtApproxD` | The answer brackets the root |
| `uni_cont` | Extracted from `uniContLipD` | The answer is a modulus of uniform continuity. The program is one addition, `n + j` |
| `banach_fixed_point` | Extracted from `banachFixedPointD`, for `1 + x/2` | The iteration has settled, if the first step is as short as the caller says |
| `symplectic_step`, `symplectic_orbit` | `tmSymplecticStep`; the orbit iterates it by a `recNat` written here | Angular momentum is conserved |
| `weierstrass_approx` | Extracted from `weierstrassApproxD`, for `x²` | **Nothing** |
| `riemann_sqr` | `tmRiemannSum` applied to `x²` | **Nothing** |
| `km_iter` | `tmKMIterClosed`, for `1 - x` | **Nothing** |
| `exp_taylor` | `tmExpTaylorClosed` | **Nothing** |
| `picard_iter` | `tmPicardIter`, for `1 + y/2` | **Nothing** |
| `newton_iter` | Extracted from `newtonIterD`, for `x²` | **Nothing** |
| `ck_advection` | Extracted from `ckAdvectionD`, for the series `1 / (n + 1)` | **Nothing** |
| `harmonic_trajectory` | `tmHarmonicStep`, iterated by a `recNat` written here | **Nothing** |
| `heat_diffusion` | Extracted from `heatDiffusionStepD` | **Nothing** |

**"Nothing" is meant literally.** For these engines HAomega's own theorem says at most "there is a value equal to this term". So
no theorem here says that the Riemann sum is near an integral, that the Taylor polynomial is near `exp`, that Newton's or the
Krasnoselskii–Mann iteration converges, or that the heat, advection and harmonic programs approximate a solution of their
equations. "Extracted" doesn't change that.

**Weierstrass.** HAomega's theorem assumes that the Bernstein polynomial of degree `n + k0` is within 2^-n of the function at
every rational number, and concludes the same. For the function here, `x²`, the assumption is false: the polynomial of degree
`k` differs from `x²` by `x (1 - x) / k`, which is large where `x` is. So the theorem says nothing about this engine, not even
between 0 and 1. `lean/Engines.lean` evaluates failures of the assumption for the degrees 0 to 5; the formula for every degree
is an argument on paper.

**Square root** (`IsRoot`). If 0 ≤ q < (bound / 2^n)² and the answer is `Some k`, then k < bound and
(k / 2^n)² ≤ q < ((k + 1) / 2^n)². The caller must supply a large enough bound. This is proved twice: in `engines` without
axioms, by hand, with an order that cross-multiplies; and in `engines_sound` from HAomega's soundness theorem.

**Uniform continuity** (`IsModulus`). If the answer is `Some m`, then for every function f from rationals to rationals with
|f x - f y| ≤ 2^j |x - y|, |x - y| < 2^-m gives |f x - f y| < 2^-n.

**Fixed point** (`Settles`). If |x0 - T x0| < 2^-k0, where T x = 1 + x/2, and the answer is `Some (m, x)`, then x is the m-th
iterate of x0, and from there on every two successive iterates are less than 2^-n apart. That T is a contraction is proved. The
premise about k0 is the caller's to check, and the engine doesn't. Nothing is said about the distance from the fixed point.

**Angular momentum** (`proofs/Conserved.antt`). If a step or an orbit answers `Some (r', v')`, then
`x' vy' - y' vx' = x vy - y vx`, as equal numerators and denominators. It holds for every force coefficient κ that is the
same number for both coordinates of a step. In `orbit`, κ is also the same for all steps, so this integrates a linear central
force. It says nothing about energy, about closeness to a true orbit, or about Kepler's inverse-square force.

## 3. HAomega in AnTT

`lean/haomega` is a copy of HAomega that compiles with Lean 4.35: 174 of 174 modules. `scripts/translate_full.sh` translates its
soundness theorem, the engines' terms and `lean/Engines.lean`, with all of Mathlib that they use, by upstream's translator.
Both kernels accept the result (6,069 declarations, none refused).

- `HAomega.soundness`: what `extract` makes of any derivation realizes its formula. This is the full system, with rationals.
- `uniCont_modulus`, `banachFixedPoint_settles`, `sqrtIndex_root`: the three statements of section 2, of `Tm.eval` of the
  engines' terms. The proofs use `soundness` at HAomega's derivations.
- `crate/sound/proofs` ties these to the code. `Numbers` proves that HAomega's arithmetic is that of `specs/`. `Relating`
  proves, for every term, that HAomega's evaluator and the one in `specs/` agree. `Agreeing` has the contracts.

What to know about the port:

- 13 files differ from the original. Most edits are to tactics. In `Sperner.lean` one derivation is cut into named pieces, so
  that AnTT can check its program within its limits.
- It is compiled with `backward.isDefEq.respectTransparency=false` and a higher `maxHeartbeats`. Both affect what Lean's
  elaborator tries. Neither changes what its kernel accepts.
- For the square root, `soundness` is used at Sperner's lemma, `spernerD`, with the colouring of the root search, and AnTT
  checks that the engine's term is that search. That the term is what `sqrtApproxD` extracts to is checked by Lean only.
- The translator is a build of upstream's sources with twelve more names in its list `base/REPAIR.txt`. For these it puts casts
  where Lean's kernel compares types by a rule that AnTT lacks.

The small core, `lean-math/haomega-realizability-lean`, is still translated by `scripts/translate_core.sh`. It has theorems that
the full tree's translation doesn't include: Type-2 continuity, and that no term decides whether a sequence is zero.

## 4. Axioms

| | Axioms |
|---|---|
| All contracts of `engines`, momentum, and its square root theorem | **none** |
| All contracts of `engines_sound` | `Prim.Axiom.lem` and `ml.Base.Choice.eps`: excluded middle, and choice |
| `HAomega.soundness` and the three engine theorems, in AnTT | the same two |
| The same, in Lean | `propext`, `Classical.choice`, `Quot.sound` |
| The five theorems of the small core | `Prim.Axiom.lem` |

- Choice comes from Mathlib's rational numbers, and excluded middle also from how the translator encodes Lean's `Prop`. Even
  the contracts of `engines_sound` that only say "this term's value" rest on both.
- AnTT's base library also declares `Prim.Axiom.ac`, so the rechecks have to allow it as input. They fail if a listed theorem
  uses it. Upstream proves from `ac` that a choice operator like `eps` exists.
- Both kernels use native arithmetic on ℕ. It is part of the kernels, and no axiom is listed for it.

## 5. What is trusted

For both crates:

1. **AnTT's kernels.** `antt-core` reads the finished files again, with no elaborator, once with each kernel. Upstream says
   that the theorem about its proved kernel doesn't cover sealing.
2. **Rattle's front end and its semantics of MIR.** The step from MIR to machine code is not covered: these are proofs
   about a library, and `cli/`, which the tests run, is an unproved program (`proved = False`) around it.

For `engines` alone:

3. **That the terms and definitions in `specs/` are HAomega's.** They are printed by `lean/EmitRattle.lean` or written by hand.

For `engines_sound`, in place of item 3:

4. **That the translator keeps the meaning** of HAomega's `Tm`, `Tm.eval`, `Q` and `D`, of the terms in `lean/Printed.lean`, and
   of the three statements in `lean/Engines.lean`. The proofs that it makes are not trusted.
5. **That the terms in `lean/Printed.lean` are the ones meant.** They are printed from `lean/Terms.lean`, and Lean's kernel checks
   that each is equal to its original.
6. **The first 40 lines of `crate/sound/specs/Lib.antt`,** which say which Lean number a Rattle number stands for.

`kmIter`, `expTaylor` and `harmonicTrajectory` take as arguments what HAomega's extracted programs have as fixed closed terms. That
they agree with those programs is only sampled, in `lean/Terms.lean`.

The emitter is not trusted, and neither is `printTm`.

## 6. Checks

| Check | Result |
|---|---|
| The emitter run again | It gives the files in the repository |
| Full `bazel build` of `//:engines` and `//sound:engines_sound`, no open goals | exit 0 |
| `scripts/recheck.sh`, each kernel, over Rattle's logic, its standard library and `engines` | both pass; the crate's joined theorem and the 18 others listed have no axioms |
| `scripts/recheck.sh sound`, each kernel, over HAomega's translation, `engines` and `engines_sound` | both pass; the 19 listed theorems have only the two axioms of section 4 |
| HAomega on Lean 4.35 | 174 of 174 modules compile |
| Its translation, both kernels | pass: 26 theorems and terms, 6,069 declarations |
| Small core, both kernels | pass: 1,370 declarations, 5,895 items for each kernel |
| Lean's `Tm.eval`, GHC 9.10.3 and Rattle on the same inputs (`tests/differential.py`) | 104,373 cases, 0 wrong. Rattle answered 43,792 of them and gave `None` for 60,581, always where expected |
| Wrong versions of the code, specs and claims (`tests/mutants.py`) | 37 of 37 refused, and the unchanged crates pass before and after |

- In the differential test the Haskell is what HAomega's own printer makes, with a definition of `predN` that the printer
  leaves out. Where Rattle answers, the text has to be the same as Lean's and Haskell's. Where it answers `None`, a separate
  Python model has to find a number that doesn't fit.
- Lean's evaluator takes time exponential in the degree of `weierstrass_approx`. Above degree 5 that engine is compared with
  Haskell only (169 cases).
- Inputs include negative numbers, zero, fractions not in lowest terms, division by zero, and the largest and smallest
  `i128` and `u128` values.
- The wrong versions are refused by Rattle's quick trial, which the unchanged crates pass. They don't go through a full
  build each.
- `docs/BENCHMARKS.md` has times. They are measurements, and no theorem here is about time or memory.
