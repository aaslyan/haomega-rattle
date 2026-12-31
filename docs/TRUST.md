# TRUST: what is proved, and what that rests on

Status: M1, 2026-12-30. `scripts/check_all.sh` repeats every check named here.

## 1. What is proved about the Rattle engines

"The code" is the MIR of the crate `engines`, not machine code (section 4). Every function has `#![total]`: it ends, and
it doesn't panic or overflow. No library function is marked unproved.

Each engine answers `Some v` or `None`:

- **`Some v`:** `v` is exactly the value of the engine's System T term, with the same numerator and denominator.
- **`None`:** some number on the way, in the order in which the code computes, doesn't fit its type (`i128`, or `u64`
  for counters). The contract is an equality, so the code can't answer `None` in any other case. An exact answer may exist
  and even be small.

| Engine | Where the term comes from | What is proved, beyond "computes this term" |
|---|---|---|
| `riemann_sqr` | HAomega's `tmRiemannSum` applied to `tmSqr` | Nothing. It is not proved to approximate an integral |
| `symplectic_step` | HAomega's `tmSymplecticStep` | `kepler::step`: angular momentum is conserved |
| `symplectic_orbit` | `tmSymplecticStep` iterated by a `recNat` written in this repo (`lean/Terms.lean`) | `kepler::orbit`: the same, for every number of steps |
| `sqrt_index` | Extracted by HAomega from its proof `sqrtApproxD` | `roots::sqrt_index`: the answer brackets the root |

For Riemann and the symplectic step, HAomega's own theorem is only "there is a value equal to this term". So for these the
engine theorem is a statement about a program, not about analysis.

**Angular momentum** (`proofs/Conserved.antt`). If a step or an orbit answers `Some (r', v')`, then
`x' vy' - y' vx' = x vy - y vx`, as equal numerators and denominators. There is no error term, since the arithmetic is
exact. It holds for every force coefficient κ that is the same number for both coordinates of a step. In `orbit`, κ is
also the same for all steps, so this integrates a linear central force. It says nothing about energy, about closeness to a
true orbit, or about Kepler's inverse-square force, where κ would change with the distance.

**Square root** (`proofs/Bracket.antt`). If 0 ≤ q < (bound / 2^n)² and the answer is `Some k`, then k < bound and
(k / 2^n)² ≤ q < ((k + 1) / 2^n)². The caller must supply a large enough bound. The comparisons are stated with
`specs.rational.less`, which cross-multiplies, and not with an order on the real numbers.

## 2. What is proved about HAomega's small core

`scripts/translate_core.sh` translates `lean-math/haomega-realizability-lean` to AnTT: 1,370 declarations behind five
theorems, all accepted by both kernels.

| Theorem | What it says |
|---|---|
| `soundness_closed` | Every closed derivation has a realizer |
| `eval_continuous2`, `soundness_continuous2` | Type-2 terms, and what is extracted at that type, are continuous |
| `not_decides_zero`, `zeroTest_not_derivable` | No term decides whether a sequence is zero, and no derivation says so |

**This core is not joined to the engines.** It has no rationals or dyadics, and nothing here proves that its `Tm.eval` and
the `eval` of `specs/SystemT.antt` agree. Its soundness theorem therefore says nothing yet about `sqrt_index`. Soundness
of the full system, with rationals, is M2.

## 3. Axioms

| | Axioms |
|---|---|
| All engine contracts, momentum and the bracket (`Rattle-engines-crate-link.theorem` joins those of all functions) | **none** |
| The five theorems of the translated core | `Prim.Axiom.lem`, excluded middle |
| `soundness` of the full HAomega, in Lean; not translated | `propext`, `Classical.choice`, `Quot.sound` |
| `Tm.eval`, `extract` and `sqrtApproxD`, in Lean | no `Classical.choice` |

- `lem` enters through the translator, which encodes Lean's `Prop` with it. So the translated proofs are not constructive
  in AnTT, even where Lean's needed no choice.
- AnTT's base library declares `lem` and `Prim.Axiom.ac`, so the recheck has to allow them as inputs.
  `scripts/recheck.sh` fails unless each kernel reports "axioms: none" for every engine theorem that it lists.
- Both kernels use native arithmetic on ℕ. It is part of the kernels, and no axiom is listed for it.

## 4. What is trusted

1. **AnTT's kernels.** `antt-core` reads the finished files again, with no elaborator, once with each kernel. Upstream says
   that the theorem about its proved kernel doesn't cover sealing.
2. **Rattle's front end and its semantics of MIR.** The step from MIR to machine code is not covered: these are proofs
   about a library, and `cli/`, which the tests run, is an unproved program (`proved = False`) around it.
3. **That the printed term is HAomega's term.** `printTm` in `lean/EmitRattle.lean` prints it, and no proof covers that.
   The rest of the emitter is not trusted: AnTT checks its output against the printed term.
4. **That the definitions in `specs/` mean what HAomega's do.** `SystemT`, `Rational`, `Dyadic` and `Natural` were written
   by hand after `Syntax.lean`, `Rationals.lean` and `Dyadics.lean`. M2 is to prove this for the translated `Tm.eval`.
5. **For the small core,** that upstream's translator keeps the meaning of the Lean statements. The copy that it reads
   differs from the source in 11 lines (imports, one notation, one linter option); the script prints them.

Items 3 and 4 are what the tests are for.

## 5. Checks

| Check | Result |
|---|---|
| Full `bazel build //:engines`, no open goals | exit 0 |
| `scripts/recheck.sh`, each kernel, over Rattle's logic, its standard library and the engines | both pass; the crate's joined theorem and the 8 listed ones have no axioms |
| Lean's `Tm.eval`, GHC 9.10.3 and Rattle on the same inputs (`tests/differential.py`) | 91,195 cases, 0 wrong. Rattle answered 33,775 of them and gave `None` for 57,420, always where expected |
| Wrong versions of the code and specs (`tests/mutants.py`) | 18 of 18 refused, and the unchanged crate passes before and after |
| Small core, both kernels | pass: 1,370 declarations, 5,895 items for each kernel |

- In the differential test the Haskell is what HAomega's own printer makes. Where Rattle answers, the text has to be the
  same as Lean's and Haskell's. Where it answers `None`, a separate Python model has to find a number that doesn't fit.
- Inputs include negative numbers, zero, fractions not in lowest terms, division by zero, and the largest and smallest
  `i128` and `u128` values. They are samples, not a proof of items 3 and 4.
- The wrong versions are refused by Rattle's quick trial, which the unchanged crate passes. They don't go through a full
  build each.
- No timing was measured. That is M3.
