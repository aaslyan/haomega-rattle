import HAomega.Dyadics

/-!
# HAomega's arithmetic by plain recursion

HAomega decides with `Decidable` and takes `Nat.gcd`, whose recursion is well-founded. Here are the same functions by
clauses and tests on `Bool`, as `crate/specs/Rational.antt` and `Dyadic.antt` have them. `crate/sound` compares its
arithmetic with these, and the theorems below say that they are HAomega's.
-/

-- Lean has no code for `Nat.modCore`, and nothing here is run.
noncomputable section

namespace Plain
open HAomega

def euclid : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | steps + 1, a, b + 1 => euclid steps (b + 1) (Nat.modCore a (b + 1))

def isZero : Nat → Bool
  | 0 => true
  | _ + 1 => false

def isNegative : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def reduced (n : Int) (d g : Nat) : Q :=
  cond (isZero g) Q.zero ⟨Int.tdiv n (Int.ofNat g), Nat.sub (Nat.div d g) 1⟩

def of (n : Int) : Nat → Q
  | 0 => Q.zero
  | d + 1 => reduced n (d + 1) (euclid (d + 1) n.natAbs (d + 1))

def quotient (a b : Q) : Q := of (Int.mul a.num (Int.ofNat b.den)) (Nat.mul a.den b.num.natAbs)

def div (a b : Q) : Q :=
  cond (isZero b.num.natAbs) Q.zero (cond (isNegative b.num) (Q.neg (quotient a b)) (quotient a b))

def less (a b : Q) : Nat :=
  cond (isNegative (Int.sub (Int.mul b.num (Int.ofNat a.den)) (Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.ofNat 1)))) 0 1

def dyadic : Int → Nat → D
  | m, 0 => ⟨m, 0⟩
  | m, k + 1 => cond (isZero (Nat.modCore m.natAbs 2)) (dyadic (Int.tdiv m (Int.ofNat 2)) k) ⟨m, k + 1⟩

theorem euclid_eq (steps a b : Nat) (enough : b ≤ steps) : euclid steps a b = Nat.gcd a b := by
  induction steps generalizing a b with
  | zero => obtain rfl : b = 0 := by omega
            simp [euclid]
  | succ steps ih =>
    cases b with
    | zero => simp [euclid]
    | succ b =>
      have small : a % (b + 1) < b + 1 := Nat.mod_lt _ (Nat.succ_pos b)
      rw [euclid, Nat.modCore_eq_mod, ih _ _ (by omega), Nat.gcd_comm (b + 1), ← Nat.gcd_rec, Nat.gcd_comm]

theorem isZero_eq (n : Nat) : isZero n = decide (n = 0) := by cases n <;> simp [isZero]

theorem isNegative_eq (n : Int) : isNegative n = decide (n < 0) := by
  cases n with
  | ofNat n => simp [isNegative]
  | negSucc n => simp [isNegative, Int.negSucc_lt_zero]

theorem cond_ite {α : Type} (p : Prop) [Decidable p] (x y : α) : cond (decide p) x y = if p then x else y := by
  by_cases h : p <;> simp [h]

theorem of_eq (n : Int) (d : Nat) : Q.of n d = of n d := by
  cases d with
  | zero => simp [Q.of, of]
  | succ d =>
    rw [of, reduced, euclid_eq _ _ _ (Nat.le_refl _), isZero_eq, cond_ite, Q.of, ite_eq_right (Nat.succ_ne_zero d)]
    rfl

theorem add_eq (a b : Q) : Q.add a b
    = of (Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den))) (Nat.mul a.den b.den) := of_eq _ _

theorem mul_eq (a b : Q) : Q.mul a b = of (Int.mul a.num b.num) (Nat.mul a.den b.den) := of_eq _ _

theorem div_eq (a b : Q) : Q.div a b = div a b := by
  have zero : (b.num.natAbs = 0) = (b.num = 0) := propext Int.natAbs_eq_zero
  rw [div, quotient, isZero_eq, isNegative_eq, cond_ite, cond_ite, ← of_eq, Q.div]
  simp only [zero]
  rfl

theorem less_eq (a b : Q) : Q.ltN a b = less a b := by
  rw [less, isNegative_eq, cond_ite, Q.ltN]
  show (if Int.mul a.num (Int.ofNat b.den) < Int.mul b.num (Int.ofNat a.den) then 1 else 0)
    = if Int.mul b.num (Int.ofNat a.den) - (Int.mul a.num (Int.ofNat b.den) + 1) < 0 then 0 else 1
  split <;> split <;> omega

theorem dyadic_eq (m : Int) (k : Nat) : D.of m k = dyadic m k := by
  induction k generalizing m with
  | zero => simp [D.of, dyadic]
  | succ k ih =>
    have even : (m.natAbs % 2 = 0) = (Int.emod m 2 = 0) := propext (by
      show _ ↔ m % 2 = 0
      omega)
    rw [dyadic, Nat.modCore_eq_mod, isZero_eq, cond_ite, ← ih, D.of]
    simp only [even]
    rfl

theorem half_eq (a : D) : D.half a = dyadic a.mant (Nat.succ a.exp) := dyadic_eq _ _

theorem twoPow_eq (k : Nat) : twoPowN k = Nat.pow 2 k := by
  induction k with
  | zero => rfl
  | succ k ih => show 2 * twoPowN k = Nat.pow 2 k * 2
                 rw [ih, Nat.mul_comm]

theorem toQ_eq (a : D) : D.toQ a = of a.mant (Nat.pow 2 a.exp) := by
  rw [D.toQ, of_eq, twoPow_eq]

end Plain
