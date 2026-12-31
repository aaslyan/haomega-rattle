import Printed
import Plain
import HAomega.Soundness
import HAomega.SquareRoot
import HAomega.QAnalysis

/-!
# What HAomega's soundness theorem says about the engines

Compiled with Lean 4.35, against the ported copy of HAomega in `lean/haomega`. Each theorem is `HAomega.soundness` at the
derivation whose program an engine runs, read as a statement about rational numbers. scripts/translate_full.sh translates
them into AnTT, and `crate/sound` carries them over to the Rattle code.

Only three of the engines have such a theorem. For the others HAomega proves that the term exists, or that its answer is
what the term computes, so there is nothing more to carry over.
-/

namespace Engines
open HAomega

/-- `exact`, but only the kernel checks that the types agree: the elaborator is slow at unfolding derivations. -/
elab "kernel_exact " t:term : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let value ← Lean.Elab.Tactic.elabTerm t none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    goal.assign (← Lean.instantiateMVars value)
    Lean.Elab.Tactic.replaceMainGoal []

/-- `rfl` that only the kernel checks. -/
elab "kernel_rfl" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, right) := (← goal.getType).eq? | throwError "not an equation"
  goal.assign (← Lean.Meta.mkEqRefl right)

/-- `HAomega.soundness` for a closed derivation. -/
theorem closed {a : Ty} {φ : Formula [] a} (D : Deriv .nil φ) : MR φ Env.nil ((extractClosed D).eval Env.nil) :=
  soundness D Env.nil Env.nil (fun _ v => nomatch v)

/-! ## HAomega's tests, as statements about rational numbers -/

/-- The value of `qabsT`. -/
def size (d : Q) : Q := (qabsT (Γ := [])).eval Env.nil d

theorem size_val (d : Q) : (size d).val = |d.val| := by
  have unfolded : size d = Nat.rec (motive := fun _ => Q) d (fun _ _ => Q.sub (Q.ofNat 0) d) (Q.ltN d (Q.ofNat 0)) := rfl
  rw [unfolded]
  rcases Q.ltN_eq_zero_or_one d (Q.ofNat 0) with h | h
  · rw [h]
    rw [Q.ltN_eq_zero_iff, Q.val_ofNat] at h
    exact (abs_of_nonneg (by simpa using h)).symm
  · rw [h]
    rw [Q.ltN_eq_one_iff, Q.val_ofNat] at h
    show (Q.sub (Q.ofNat 0) d).val = _
    rw [Q.val_sub, Q.val_ofNat, abs_of_neg (by simpa using h)]
    simp

/-- The value of `qclose`. -/
def close (k : Nat) (x y : Q) : Nat := (qclose (Γ := [])).eval Env.nil k x y

theorem close_iff (k : Nat) (x y : Q) : close k x y = 1 ↔ |x.val - y.val| < 1 / 2 ^ k := by
  have unfolded : close k x y = Q.ltN (size (Q.sub x y)) ((qpow2 (Γ := [])).eval Env.nil k) := rfl
  rw [unfolded, qpow2_eval, Q.ltN_eq_one_iff, size_val, Q.val_sub, toQ_pow2neg_val]

/-! ## Looking up a variable, for crate/sound -/

theorem env_here {Γ : List Ty} {σ : Ty} (x : σ.interp) (e : Env Γ) : Env.cons x e σ .here = x := rfl

theorem env_there {Γ : List Ty} {σ τ : Ty} (x : σ.interp) (e : Env Γ) (v : Var Γ τ) : Env.cons x e τ (.there v) = e τ v := rfl

/-! ## Uniform continuity -/

/-- `Pilots.uniCont j` is a modulus of uniform continuity for every `f` with the Lipschitz constant `2 ^ j`. -/
theorem uniCont_sound (f : Q → Q) (j : Nat)
    (lipschitz : ∀ x y : Q, |(f x).val - (f y).val| ≤ 2 ^ j * |x.val - y.val|) (n : Nat) (x y : Q)
    (near : |x.val - y.val| < 1 / 2 ^ (Printed.uniCont.eval Env.nil j n)) :
    |(f x).val - (f y).val| < 1 / 2 ^ n := by
  have premise : ∀ u v : Q, Q.ltN (Q.mul (((qpow2pos (Γ := [])).eval Env.nil) j) (size (Q.sub u v)))
      (size (Q.sub (f u) (f v))) = 0 := fun u v => by
    rw [qpow2pos_eval_eq, Q.ltN_eq_zero_iff, Q.val_mul, qpow2posVal_val, size_val, size_val, Q.val_sub, Q.val_sub]
    exact lipschitz u v
  rw [← close_iff] at near ⊢
  have all : close (Printed.uniCont.eval Env.nil j n) x y = 1 → close n (f x) (f y) = 1 := by
    kernel_exact closed (uniContLipD (Γ := []) (Δ := Ctx.nil)) f j (fun _ _ => ()) premise n x y ()
  exact all near

/-! ## The iteration of a contraction -/

/-- The contraction of `Pilots.banachFixedPoint`: `1 + 1/2 · x`. -/
def step (x : Q) : Q := Q.add (Q.ofNat 1) (Q.mul (Q.div (Q.ofNat 1) (Q.ofNat 2)) x)

def iterate (x : Q) (n : Nat) : Q := Nat.rec (motive := fun _ => Q) x (fun _ y => step y) n

theorem step_val (x : Q) : (step x).val = 1 + 1 / 2 * x.val := by
  unfold step
  rw [Q.val_add, Q.val_mul, Q.val_div _ _ (by decide), Q.val_ofNat, Q.val_ofNat]
  norm_num

theorem step_contracts (u v : Q) (m : Nat) (near : close m u v = 1) : close (m + 1) (step u) (step v) = 1 := by
  rw [close_iff] at near ⊢
  rw [step_val, step_val, show 1 + 1 / 2 * u.val - (1 + 1 / 2 * v.val) = 1 / 2 * (u.val - v.val) by ring, abs_mul,
    show |(1 : Rat) / 2| = 1 / 2 by norm_num, pow_succ, show (1 : Rat) / (2 ^ m * 2) = 1 / 2 * (1 / 2 ^ m) by ring]
  linarith

/-- If the first step from `x0` is shorter than `2 ^ -k0`, the answer is the iterate at the count, and from there on every
step is shorter than `2 ^ -n`. -/
theorem banachFixedPoint_sound (x0 : Q) (k0 n : Nat) (seed : |x0.val - (step x0).val| < 1 / 2 ^ k0) :
    (Printed.banachFixedPoint.eval Env.nil x0 k0 n).2
        = iterate x0 (Printed.banachFixedPoint.eval Env.nil x0 k0 n).1
      ∧ ∀ d, |(iterate x0 ((Printed.banachFixedPoint.eval Env.nil x0 k0 n).1 + d)).val
          - (iterate x0 ((Printed.banachFixedPoint.eval Env.nil x0 k0 n).1 + d + 1)).val| < 1 / 2 ^ n := by
  rw [← close_iff] at seed
  have all : (Printed.banachFixedPoint.eval Env.nil x0 k0 n).2
        = iterate x0 (Printed.banachFixedPoint.eval Env.nil x0 k0 n).1
      ∧ ∀ d, close n (iterate x0 ((Printed.banachFixedPoint.eval Env.nil x0 k0 n).1 + d))
          (iterate x0 ((Printed.banachFixedPoint.eval Env.nil x0 k0 n).1 + d + 1)) = 1 := by
    kernel_exact closed (banachFixedPointD (Γ := []) (Δ := Ctx.nil)) step x0 k0 (fun _ _ _ _ => ())
      (fun u v m _ near => step_contracts u v m near) () seed n
  exact ⟨all.1, fun d => (close_iff _ _ _).mp (all.2 d)⟩

/-! ## The square root -/

/-- The value of `sqColour`. -/
def colour (q : Q) (n k : Nat) : Nat := (sqColour (Γ := [])).eval (Env.cons (σ := .nat) 0 (Env.cons (σ := .nat) n (Env.cons (σ := .rat) q Env.nil))) k

theorem colour_is (q : Q) (n k : Nat) : colour q n k = sqColourVal q n k := by
  have unfolded : colour q n k = Q.ltN q
      (Q.mul (Q.mul (Q.ofNat k) (((qpow2 (Γ := [])).eval Env.nil) n)) (Q.mul (Q.ofNat k) (((qpow2 (Γ := [])).eval Env.nil) n))) := rfl
  rw [unfolded, qpow2_eval]
  rfl

theorem colour_grows (q : Q) (n : Nat) {k l : Nat} (le : k ≤ l) (one : sqColourVal q n k = 1) : sqColourVal q n l = 1 := by
  rw [sqColourVal_eq_one_iff] at one ⊢
  refine lt_of_lt_of_le one ?_
  have : (k : Rat) ≤ l := by exact_mod_cast le
  gcongr

/-- What the formula of Sperner's lemma says about any realizer. -/
theorem sperner_meaning (r : Nat → (Nat → Nat) → Unit → Unit → Nat × ((Nat × Unit) × (Unit → Unit)))
    (sound : MR (.all .nat (.all (.arrow .nat .nat)
      (.imp (.eq (.app (.var .here) .zero) .zero)
      (.imp (.eq (.app (.var .here) (.var (.there .here))) (.succ .zero))
        (.ex .nat (.and
          (.ex .nat (.eq (.add (.succ (.var (.there .here))) (.var .here)) (.var (.there (.there (.there .here))))))
          ((Formula.eq (.app (.var (.there .here)) (.var .here))
            (.app (.var (.there .here)) (.succ (.var .here)))).neg)))))) : Formula [] _) Env.nil r)
    (n : Nat) (c : Nat → Nat) (first : c 0 = 0) (last : c n = 1) :
    (∃ d : Nat, (r n c () ()).1 + 1 + d = n) ∧ (c (r n c () ()).1 = c ((r n c () ()).1 + 1) → False) := by
  have both : (r n c () ()).1 + 1 + (r n c () ()).2.1.1 = n
      ∧ (Unit → c (r n c () ()).1 = c ((r n c () ()).1 + 1) → False) := by
    kernel_exact sound n c () first () last
  exact ⟨⟨_, both.1⟩, both.2 ()⟩

/-! The program of Sperner's lemma, a piece at a time. `branch`, `invariantOf` and `searchOf` are the extractor's own clauses. -/

/-- What the extractor makes of `orE`. -/
abbrev branch {Γ : List Ty} {a b c : Ty} (r : Tm Γ (.prod .nat (.prod a b))) (x : Tm (a :: Γ) c) (y : Tm (b :: Γ) c) : Tm Γ c :=
  .recNat (x.subst1 (.fst (.snd r))) (.lam (.lam ((y.subst1 (.snd (.snd r))).wk.wk))) (.fst r)

abbrev Crossing : Ty := .prod .nat (.prod (.prod .nat .unit) (.arrow .unit .unit))
abbrev Found : Ty := .prod .nat (.prod .unit Crossing)
abbrev Known : List Ty := [.arrow .unit .unit, Found, .unit, .unit, .nat, .arrow .nat .nat, .nat]

abbrev crossing : Tm (.unit :: Known) Found :=
  .pair (.succ .zero) (.pair .star (.pair (.var (.there (.there (.there (.there (.there .here))))))
    (.pair (.pair .zero .star) (.lam (.app (.var (.there (.there .here))) .star)))))

abbrev carrying : Tm (Crossing :: Known) Found :=
  .app (.app (.lam (.lam (.pair (.succ .zero) (.pair .star (.pair (.var .here)
    (.pair (.app (.app (.lam (.lam (.pair (.succ (.var .here)) .star))) (.snd (.fst (.var (.there .here)))))
      (.fst (.fst (.var (.there .here))))) (.snd (.var (.there .here))))))))) (.snd (.var .here))) (.fst (.var .here))

theorem cross_program : extract (spCrossD (Γ := []) (Δ := Ctx.nil)) = crossing := by kernel_rfl
theorem carry_program : extract (spCarryD (Γ := []) (Δ := Ctx.nil)) = carrying := by kernel_rfl

abbrev invariantOf (x : Tm (.unit :: Known) Found) (y : Tm (Crossing :: Known) Found) :
    Tm [.unit, .unit, .arrow .nat .nat, .nat] (.arrow .nat Found) :=
  .lam (.recNat
    (Tm.wk (.pair .zero (.pair (.var (.there .here)) (Tm.dflt _))))
    (Tm.wk (.lam (Tm.rename (Ren.exch [.unit, .unit]) (.lam (branch
      (.pair (Tm.eqTest (.app (.var (.there (.there (.there (.there .here))))) (.succ (.var (.there (.there (.there .here)))))) .zero)
        (.pair .star (Tm.dflt _)))
      (.pair .zero (.pair (.var .here) (Tm.dflt _)))
      (branch (Tm.wk (.var .here)) x y))))))
    (.var .here))

theorem invariant_program (cross) (carry) : extract (spInvD (Γ := []) (Δ := Ctx.nil) cross carry)
    = invariantOf (extract cross) (extract carry) := by kernel_rfl

abbrev searchOf (invariant : Tm [.unit, .unit, .arrow .nat .nat, .nat] (.arrow .nat Found)) :
    Tm [] (.arrow .nat (.arrow (.arrow .nat .nat) (.arrow .unit (.arrow .unit Crossing)))) :=
  .lam (Tm.rename (Ren.exch []) (.lam (Tm.rename (Ren.exch []) (.lam (.lam
    (branch (.app invariant (.var (.there (.there (.there .here))))) (Tm.dflt _) (.var .here)))))))

theorem search_program (invariant) : extractClosed (spernerOf (Γ := []) (Δ := Ctx.nil) invariant)
    = searchOf (extract invariant) := by kernel_rfl

/-- The program of Sperner's lemma. -/
theorem sperner_program : extractClosed (spernerD (Γ := []) (Δ := Ctx.nil)) = searchOf (invariantOf crossing carrying) :=
    (search_program _).trans (congrArg searchOf ((invariant_program _ _).trans
      ((congrArg (invariantOf · _) cross_program).trans (congrArg (invariantOf _ ·) carry_program))))

/-- The scan that Sperner's invariant runs, as a function on values. -/
def scan (c : Nat → Nat) (m : Nat) : Found.interp :=
  Nat.rec (motive := fun _ ↦ Found.interp) (0, (), (Tm.dflt Crossing).eval Env.nil)
    (fun k last ↦ Nat.rec (motive := fun _ ↦ Found.interp) (0, (), (Tm.dflt Crossing).eval Env.nil)
      (fun _ _ ↦ Nat.rec (motive := fun _ ↦ Found.interp) (1, (), k, ((0, ()), fun _ ↦ ()))
        (fun _ _ ↦ (1, (), last.2.2.1, ((last.2.2.2.1.1 + 1, ()), last.2.2.2.2))) last.1)
      ((Tm.eqTest (.var .here) .zero).eval (Env.cons (σ := .nat) (c (k + 1)) Env.nil))) m

/-- Where the scan's result is a crossing, that crossing. -/
def found (r : Found.interp) : Crossing.interp :=
  Nat.rec (motive := fun _ ↦ Crossing.interp) ((Tm.dflt Crossing).eval Env.nil) (fun _ _ ↦ r.2.2) r.1

abbrev here (n : Nat) (c : Nat → Nat) : Env [.unit, .unit, .arrow .nat .nat, .nat] :=
  Env.cons (σ := .unit) () (Env.cons (σ := .unit) () (Env.cons (σ := .arrow .nat .nat) c (Env.cons (σ := .nat) n Env.nil)))

theorem scan_program (n : Nat) (c : Nat → Nat) : (invariantOf crossing carrying).eval (here n c) = scan c := by
  simp only [Tm.wk, Tm.eval, Tm.eval_rename, Tm.eval_subst1]
  kernel_rfl

theorem search_value (invariant) (n : Nat) (c : Nat → Nat) :
    (searchOf invariant).eval Env.nil n c () () = found (invariant.eval (here n c) n) := by
  simp only [Tm.wk, Tm.eval, Tm.eval_rename, Tm.eval_subst1]
  kernel_rfl

theorem engine_program (q : Q) (n bound : Nat) :
    Printed.sqrtIndex.eval Env.nil q n bound = (found (scan (colour q n) bound)).1 := by kernel_rfl

/-- The square root's search is Sperner's, for the colouring that tells whether `(k / 2 ^ n)²` is above `q`. The derivation
`sqrtApproxD` is Sperner's lemma at this colouring. -/
theorem sqrt_program (q : Q) (n bound : Nat) : Printed.sqrtIndex.eval Env.nil q n bound
    = ((searchOf (invariantOf crossing carrying)).eval Env.nil bound (colour q n) () ()).1 := by
  rw [search_value, scan_program, engine_program]

/-- The answer `k` is below the bound, and `(k / 2 ^ n)² ≤ q < ((k + 1) / 2 ^ n)²`. -/
theorem sqrtIndex_sound (q : Q) (n bound : Nat) (low : 0 ≤ q.val) (high : q.val < ((bound : Rat) / 2 ^ n) ^ 2) :
    Printed.sqrtIndex.eval Env.nil q n bound < bound
      ∧ (((Printed.sqrtIndex.eval Env.nil q n bound : Nat) : Rat) / 2 ^ n) ^ 2 ≤ q.val
      ∧ q.val < ((((Printed.sqrtIndex.eval Env.nil q n bound : Nat) : Rat) + 1) / 2 ^ n) ^ 2 := by
  have first : colour q n 0 = 0 := (colour_is q n 0).trans (sqrt_lower_premise q n low)
  have last : colour q n bound = 1 := (colour_is q n bound).trans ((sqColourVal_eq_one_iff q n bound).mpr high)
  have all := sperner_meaning _ (closed (spernerD (Γ := []) (Δ := Ctx.nil))) bound (colour q n) first last
  rw [sperner_program, ← sqrt_program] at all
  have all : ∃ k : Nat, k = Printed.sqrtIndex.eval Env.nil q n bound ∧ (∃ d : Nat, k + 1 + d = bound)
      ∧ (colour q n k = colour q n (k + 1) → False) := ⟨_, rfl, all⟩
  obtain ⟨k, is, ⟨d, sum⟩, differ⟩ := all
  have below : k < bound := by omega
  rw [← is]
  rw [colour_is, colour_is] at differ
  have zero : sqColourVal q n k = 0 := by
    rcases Q.ltN_eq_zero_or_one q (Q.mul (Q.mul (Q.ofNat k) (D.toQ (D.pow2neg n))) (Q.mul (Q.ofNat k) (D.toQ (D.pow2neg n)))) with h | h
    · exact h
    · exact (differ (Eq.trans (show sqColourVal q n k = 1 from h) (colour_grows q n (Nat.le_succ k) h).symm)).elim
  have one : sqColourVal q n (k + 1) = 1 := by
    rcases Q.ltN_eq_zero_or_one q (Q.mul (Q.mul (Q.ofNat (k + 1)) (D.toQ (D.pow2neg n))) (Q.mul (Q.ofNat (k + 1)) (D.toQ (D.pow2neg n)))) with h | h
    · exact (differ (zero.trans (show sqColourVal q n (k + 1) = 0 from h).symm)).elim
    · exact h
  refine ⟨below, (sqColourVal_eq_zero_iff q n k).mp zero, ?_⟩
  have := (sqColourVal_eq_one_iff q n (k + 1)).mp one
  push_cast at this
  exact this

/-! ## What the Weierstrass engine's theorem doesn't say

`weierstrassApproxD` concludes, from the premise that HAomega's Bernstein polynomials of `f` come within `2 ^ -n` of `f` at
every rational number, just that. The engine runs it for `x²`, whose Bernstein polynomial of degree `k` differs from it by
`x (1 - x) / k`, which is large where `x` is. So the premise fails there. These are samples at `n = 0` and `x = -k`. -/

#guard (List.range 6).all fun k =>
  let x := Q.neg (Q.ofNat k)
  let x := if k = 0 then Q.ofNat 1 else x
  close 0 ((Printed.weierstrassApprox.eval Env.nil k 0 x).2) (Q.mul x x) == 0


/-! ## The statements, as properties of an answer -/

/-- `m` is a modulus of uniform continuity, at the precision `2 ^ -n`, of every function with the Lipschitz constant `2 ^ j`. -/
def IsModulus (j n m : Nat) : Prop :=
  ∀ f : Q → Q, (∀ x y : Q, |(f x).val - (f y).val| ≤ 2 ^ j * |x.val - y.val|) →
    ∀ x y : Q, |x.val - y.val| < 1 / 2 ^ m → |(f x).val - (f y).val| < 1 / 2 ^ n

/-- If the first step from `x0` is shorter than `2 ^ -k0`, then `x` is the iterate at the count `m`, and from there on
every step is shorter than `2 ^ -n`. -/
def Settles (x0 : Q) (k0 n : Nat) (m : Nat) (x : Q) : Prop :=
  |x0.val - (step x0).val| < 1 / 2 ^ k0 →
    x = iterate x0 m ∧ ∀ d, |(iterate x0 (m + d)).val - (iterate x0 (m + d + 1)).val| < 1 / 2 ^ n

/-- For a `q` from 0 up to, but not at, the square of `bound / 2 ^ n`, `k` is below the bound and
`(k / 2 ^ n)² ≤ q < ((k + 1) / 2 ^ n)²`. -/
def IsRoot (q : Q) (n bound k : Nat) : Prop :=
  0 ≤ q.val → q.val < ((bound : Rat) / 2 ^ n) ^ 2 →
    k < bound ∧ ((k : Rat) / 2 ^ n) ^ 2 ≤ q.val ∧ q.val < (((k : Rat) + 1) / 2 ^ n) ^ 2

theorem uniCont_modulus (j n : Nat) : IsModulus j n (Printed.uniCont.eval Env.nil j n) :=
  fun f lipschitz x y near => uniCont_sound f j lipschitz n x y near

theorem banachFixedPoint_settles (x0 : Q) (k0 n : Nat) :
    Settles x0 k0 n (Printed.banachFixedPoint.eval Env.nil x0 k0 n).1 (Printed.banachFixedPoint.eval Env.nil x0 k0 n).2 :=
  fun seed => banachFixedPoint_sound x0 k0 n seed

theorem sqrtIndex_root (q : Q) (n bound : Nat) : IsRoot q n bound (Printed.sqrtIndex.eval Env.nil q n bound) :=
  fun low high => sqrtIndex_sound q n bound low high

#print axioms uniCont_modulus
#print axioms banachFixedPoint_settles
#print axioms sqrtIndex_root

end Engines

/-! What scripts/translate_full.sh translates, with everything that these use. -/
-- root: Engines.env_here
-- root: Engines.env_there
-- root: Engines.uniCont_modulus
-- root: Engines.banachFixedPoint_settles
-- root: Engines.sqrtIndex_root
-- root: Plain.add_eq
-- root: Plain.mul_eq
-- root: Plain.div_eq
-- root: Plain.less_eq
-- root: Plain.half_eq
-- root: Plain.toQ_eq
-- root: Printed.riemannSqr
-- root: Printed.symplecticStep
-- root: Printed.symplecticOrbit
-- root: Printed.sqrtIndex
-- root: Printed.uniCont
-- root: Printed.banachFixedPoint
-- root: Printed.weierstrassApprox
-- root: Printed.kmIter
-- root: Printed.expTaylor
-- root: Printed.picardIter
-- root: Printed.newtonIter
-- root: Printed.ckAdvection
-- root: Printed.harmonicTrajectory
-- root: Printed.heatDiffusion
