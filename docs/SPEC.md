# SPEC: HAomega to Rattle and AnTT

Status: M2, 2026-12-30. Sections 4 and 5 describe what is built; the rest is M0's survey. "Measured" means it was run on
`server` (x86-64 Linux); "read" means it was taken from the sources and not run.

## 1. Findings that change the brief

| The brief says | Found | Consequence |
|---|---|---|
| HAomega uses no `Classical.choice` | Measured: `Tm.eval`, `extract`, `hsOf_correct` and the four audited derivations don't. **`soundness` does**, through `QArith` and 3,070 Mathlib constants | Soundness for the full language needs translated Mathlib. Programs don't |
| It stays in Stratum L | Measured: `Tm.eval` depends on `propext`, `Quot.sound` and `Acc.rec` (from `tiRec`) | Outside the prototype's pure stratum |
| `lean2antt_strat.py` can carry HAomega | Measured: it stops at the first `Nat` or `Int`, and silently drops dotted names (`Ty.swap`), then reports "passed" | Not used. The upstream translator is (section 5) |
| 10 proved engines | `EXTRACTED_ANALYSIS.md` lists 10 and the milestones name 13. Most have tautological specifications (section 3) | Claims are worded per engine |
| β-reduction removes all closures | False for `tmBinom` in Weierstrass, whose `recNat` has result type `nat → nat` | Needs its own lowering (section 4.4) |
| `amcr` shows the build pattern | It holds only a scaffold. `gate-rattle/crate` has the working proofs, both-kernel recheck and benchmark | Follow `gate-rattle` |
| `EmitHaskell` is a ready baseline | Read: `pred` prints as `predN`, which its prelude doesn't define | Weierstrass needs a prelude supplement, kept in this repo |

## 2. Source language

`Tm Γ τ` is intrinsically typed System T with de Bruijn variables.

- **Types:** `unit nat rat dyad arrow prod`, plus `ord` and `hyd`.
- **Used by the engines:** `var lam app star pair fst snd zero succ add recNat pred`, `qnat qadd qsub qmul qdiv qlt`, and
  `dnat dhalf dtoq`. The emitter refuses everything else (ordinals, hydras, `tiRec`) with an error.
- **`recNat z s n`** is `Nat.rec`: the step gets the index `k`, then the accumulator.
- **`Q`** is `num : Int` and `denPred : Nat`, so the denominator is positive by construction. `Q.of` divides by the gcd.
  `a / 0 = 0`. The type also contains unreduced values such as 2/4, and `add x 0` reduces them.
- **`D`** is `mant · 2^-exp` with trailing zero bits removed.

The Rattle operations follow the same algorithm step by step. They then agree with Lean on unreduced inputs too, and need
no precondition that inputs are reduced.

## 3. Engines, and what each theorem says

| Engine | What the `Deriv` theorem says | Class |
|---|---|---|
| `sqrtApprox` | A colour change between 0 and K gives a crossing index below K | Substantive |
| `banachFixedPoint` | Contraction and seed bound give the iterate and a bound on later gaps, by induction | Substantive |
| `uniCont` | A Lipschitz bound gives the modulus n + j | Substantive; the program is one addition |
| `weierstrassApprox` | Assumes that the Bernstein polynomial is within 2^-n of f, and concludes the same | Conditional: the premise is the conclusion |
| `tmRiemannSum`, `kmExtracted`, `expTaylor`, `harmonicTrajectory` | "There is a y equal to this term" | Tautological |
| `newtonIter`, `symplecticStep`, `ckAdvection`, `heatDiffusion` | "There is an f equal to this term" | Tautological |
| `picardIter` | None for `tmPicardIter` itself | Term only |

HAomega's own notes say the same of several of these. For a tautological engine, the Rattle theorem is
"the compiled code computes this System T term". It is not a theorem of analysis, and no document here may say otherwise.
`sqrtApprox` returns the **last** crossing, so a binary search or an early exit would not be a faithful extraction.

## 4. Pipeline 1: System T to Rattle

`Tm` → erase → normalize → share → loop IR → `.rt`, its AnTT spec, and its loop invariants.

The emitter is Lean code in this repo (`lean/EmitRattle.lean`) that imports HAomega. It needs no translator.

1. **Erase.** `unit`, `τ → 1` and products of erased types carry no data. Arguments, pairs and binders of those types go.
2. **Normalize.** Specialize to closed operator arguments (such as `tmSqr`), then reduce β and projections.
3. **Share.** Bind repeated subterms once. The raw `sqrtApprox` term contains its whole scan twice.
4. **Lower `recNat`** by its result type:
   - Data: a `while` loop over `k`, with one mutable variable per component.
   - A step that ignores its accumulator (outer `recNat` of Bernstein): run only the last step.
   - A tag known to be 0 or 1 (from `orE`): `if`/`else`.
   - A function type (`tmBinom`): a call of `natural::binomial`, with a proof that it equals the term. Any other case is refused.

### Contract

    ensures checked { result ≡ specs.ENGINE.checked args }
    ensures exact { (v : _) → result ≡ Some v → v ≡ specs.ENGINE.exact args }

- `specs.ENGINE.term` is the System T term itself, as a value of the type `Tm` in `specs/SystemT.antt`, and
  `exact args` is its value under `eval` there. So nothing about the emitter's simplifications is trusted.
- `specs.ENGINE.checked` is the same arithmetic where a number that doesn't fit its machine type gives `None`. This clause
  rules out code that always answers `None`, which `exact` alone would allow.

This replaces M0's plan of `hit` and `miss` clauses and of a Lean proof that normalizing keeps `Tm.eval`. AnTT now proves,
for each engine, that the simplified program has the term's value. For Riemann and one symplectic step it does so by
computing both sides. `sqrtApprox`, the orbit and Weierstrass need an induction, written by hand.

### Number representation

Rattle's library has `i128` and `u128`, and no general big integer. These are the last sizes at which every intermediate
fits, from a Python model of the same algorithm (not from Rattle):

| Engine, input | signed 64-bit | signed 128-bit |
|---|---:|---:|
| Newton, x² = 2 from 1 | 5 steps | 6 steps |
| Symplectic, dt = 1/8 | 5 | 11 |
| Symplectic, dt = 1/10 | 5 | 10 |
| Taylor of exp at 1/2 | 10 | 17 |
| Harmonic, dt = 1/4 | 17 | 33 |
| Heat, r = 1/4 | 31 | 63 |
| Banach, 1 + y/2 | 62 | 126 |
| `sqrtApprox` of 2, bits of precision | 30 | 62 |
| Riemann, x², h = 1/8 | over 5,000 | over 5,000 |
| Krasnoselskii–Mann, 1 - x | over 400 | over 400 |

Exact Newton doubles its digits at each step, so no fixed width gets far. Decided: **checked `i128`**, where a result is
exact or `None`, and no big integer library.

## 5. Pipeline 2: Lean to AnTT

Use the translator in `gate-rattle/rattle/antt/mathlib/tools`, read-only, as `gate-rattle/scripts/translate_gate.sh` does.
It needs Lean 4.35.0.

Measured on the small core, `lean-math/haomega-realizability-lean`. It has the same `Tm`, `Deriv`, `MR` and `extract`, but
no rationals, and its order is a parameter. The copy needed three edits: drop the Mathlib import, define the `ℕ` notation,
and remove one linter option.

| | Result |
|---|---|
| Translated and accepted by AnTT's elaborator | 2,491 of 2,606 declarations; 0 refused |
| Not translated | 115, all from `HsVal`, a nested inductive type used only by the Haskell-compiler proof |
| `soundness_closed`, `eval_continuous2`, `soundness_continuous2`, `not_decides_zero`, `zeroTest_not_derivable` | **Passed by both kernels**: 1,370 declarations, 5,895 items each |
| Axioms of those five | `Prim.Axiom.lem` only; native ℕ is on |

So "no axioms" is not reachable by this route: `lem` comes from how the translator encodes `Prop`.

### The full tree (M2)

- **Port.** `lean/haomega` is a copy, first committed unchanged, then edited for Lean 4.35. `scripts/port.sh` compiles it.
- **Translation.** `scripts/translate_full.sh` translates `HAomega.soundness`, the engines' terms (`lean/Printed.lean`), their
  theorems (`lean/Engines.lean`) and plain forms of the arithmetic (`lean/Plain.lean`), with the parts of Mathlib that they use.
  Each declaration stays within AnTT's default limit of steps, because the Rattle build has no higher one.
- **`crate/sound`** is a Rattle library whose logic includes that translation. It proves that the two arithmetics and the two
  evaluators agree, and carries HAomega's theorems over to the code.

## 6. Trust

See `docs/TRUST.md`.
