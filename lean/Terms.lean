import HAomega.SquareRoot
import HAomega.DerivFTC
import HAomega.ExtractedEngines
import HAomega.UniformContinuity
import HAomega.BanachModulus
import HAomega.Weierstrass
import HAomega.FixedPoint
import HAomega.Taylor
import HAomega.ODEExtraction

/-!
# The terms that the engines compute

Each is a closed term of HAomega. Where HAomega's term takes a function, it is applied to an example here, since the code
has no functions as arguments. `lake`-free usage is in `scripts/emit.sh`.
-/

namespace Pilots
open HAomega

/-- `λ h n. tmRiemannSum (λ x. x²) h n`. -/
def riemannSqr : Tm [] (.arrow .rat (.arrow .nat .rat)) := .app tmRiemannSum tmSqr

abbrev Pt : Ty := .prod .rat .rat

/-- `λ r v dt κ. tmSymplecticStep r v dt κ`. -/
def symplecticStep : Tm [] (.arrow Pt (.arrow Pt (.arrow .rat (.arrow .rat (.prod Pt Pt))))) := tmSymplecticStep

/-- `n` symplectic steps, for a trajectory: `λ r v dt κ n. recNat (r, v) (λ _ s. tmSymplecticStep s.1 s.2 dt κ) n`. -/
def symplecticOrbit : Tm [] (.arrow Pt (.arrow Pt (.arrow .rat (.arrow .rat (.arrow .nat (.prod Pt Pt)))))) :=
  .lam (.lam (.lam (.lam (.lam (.recNat
    (.pair (.var (.there (.there (.there (.there .here))))) (.var (.there (.there (.there .here)))))
    (.lam (.lam (.app (.app (.app (.app tmSymplecticStep (.fst (.var .here))) (.snd (.var .here)))
      (.var (.there (.there (.there (.there .here)))))) (.var (.there (.there (.there .here)))))))
    (.var .here))))))

/-- The program that HAomega extracts from the proof of `sqrtApproxD`, applied to the empty realizers of its two
premises, as `sqrtApproxX` does: `λ q n K. fst (extractClosed sqrtApproxD q n K star star)`. -/
def sqrtIndex : Tm [] (.arrow .rat (.arrow .nat (.arrow .nat .nat))) :=
  .lam (.lam (.lam (.fst (.app (.app (.app (.app (.app
    (extractClosed (sqrtApproxD (Γ := []) (Δ := Ctx.nil))).wk.wk.wk
    (.var (.there (.there .here)))) (.var (.there .here))) (.var .here)) .star) .star))))

/-! ## Milestone 2 -/

/-- 1 / 2. -/
def half {Γ : List Ty} : Tm Γ .rat := .qdiv (.qnat (.succ .zero)) (.qnat (.succ (.succ .zero)))

/-- `λ x. 1 + 1/2 · x`, a contraction with the fixed point 2. HAomega's example `picardT`. -/
def contraction : Tm [] (.arrow .rat .rat) :=
  .lam (.qadd (.qnat (.succ .zero)) (.qmul half (.var .here)))

/-- `λ x. x + x`. -/
def double : Tm [] (.arrow .rat .rat) := .lam (.qadd (.var .here) (.var .here))

/-- The realizer of a premise that carries no data. -/
def quiet2 {Γ : List Ty} : Tm Γ (.arrow .rat (.arrow .rat .unit)) := .lam (.lam .star)

/-- The modulus that HAomega extracts from `uniContLipD`: `λ j n. fst (extracted f j _ n)`. No function `f` changes the
answer. The term here is applied to `λ x. x + x`. -/
def uniCont : Tm [] (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (.fst (.app (.app (.app (.app
    (extractClosed (uniContLipD (Γ := []) (Δ := Ctx.nil))).wk.wk double.wk.wk) (.var (.there .here))) quiet2) (.var .here))))

/-- The count and the iterate that HAomega extracts from `banachFixedPointD`, for `contraction`:
`λ x0 k0 n. (fst r, fst (snd r))` where `r = extracted contraction x0 k0 _ _ n`. -/
def banachFixedPoint : Tm [] (.arrow .rat (.arrow .nat (.arrow .nat (.prod .nat .rat)))) :=
  let r : Tm [.nat, .nat, .rat] (.prod .nat (.prod .rat (.prod .unit (.arrow .nat .unit)))) :=
    .app (.app (.app (.app (.app (.app
      (extractClosed (banachFixedPointD (Γ := []) (Δ := Ctx.nil))).wk.wk.wk contraction.wk.wk.wk)
      (.var (.there (.there .here)))) (.var (.there .here))) (.lam (.lam (.lam (.lam .star))))) .star) (.var .here)
  .lam (.lam (.lam (.pair (.fst r) (.fst (.snd r)))))

/-- The degree and the value that HAomega extracts from `weierstrassApproxD`, for `λ x. x²`:
`λ k0 n x. (fst r, fst (snd r) x)` where `r = extracted (λ x. x²) (λ n. n) k0 _ n`. -/
def weierstrassApprox : Tm [] (.arrow .nat (.arrow .nat (.arrow .rat (.prod .nat .rat)))) :=
  let r : Tm [.rat, .nat, .nat] (.prod .nat (.prod (.arrow .rat .rat) (.arrow .rat .unit))) :=
    .app (.app (.app (.app (.app
      (extractClosed (weierstrassApproxD (Γ := []) (Δ := Ctx.nil))).wk.wk.wk tmSqr.wk.wk.wk) (.lam (.var .here)))
      (.var (.there (.there .here)))) (.lam (.lam .star))) (.var (.there .here))
  .lam (.lam (.lam (.pair (.fst r) (.app (.fst (.snd r)) (.var .here)))))

/-- HAomega's `tmKMIterClosed` for its example `λ x. 1 - x`: `λ x0 n. ...`. -/
def kmIter : Tm [] (.arrow .rat (.arrow .nat .rat)) := .app tmKMIterClosed tmReflectUnit

/-- HAomega's `tmExpTaylorClosed`: `λ n x. ...`. -/
def expTaylor : Tm [] (.arrow .nat (.arrow .rat .rat)) := tmExpTaylorClosed

/-- HAomega's `tmPicardIter` at the rationals, for `contraction`: `λ y0 n. ...`. -/
def picardIter : Tm [] (.arrow .rat (.arrow .nat .rat)) :=
  .lam (.app (.app tmPicardIter (.var .here)) contraction.wk)

/-- What HAomega extracts from `newtonIterD`, for `x²` and its derivative `x + x`: `λ y x0 n. ...`. -/
def newtonIter : Tm [] (.arrow .rat (.arrow .rat (.arrow .nat .rat))) :=
  .app (.app (.fst (extractClosed newtonIterD)) tmSqr) double

/-- What HAomega extracts from `ckAdvectionD`, for the series `λ n. 1 / (n + 1)`: `λ j k. ...`. -/
def ckAdvection : Tm [] (.arrow .nat (.arrow .nat .rat)) :=
  .app (.fst (extractClosed ckAdvectionD)) (.lam (.qdiv (.qnat (.succ .zero)) (.qnat (.succ (.var .here)))))

/-- `n` harmonic steps: `λ s dt n. recNat s (λ _ s. tmHarmonicStep s dt) n`. HAomega's `harmonicTrajectoryExtracted` is
this for a closed `s` and `dt`. -/
def harmonicTrajectory : Tm [] (.arrow Pt (.arrow .rat (.arrow .nat Pt))) :=
  .lam (.lam (.lam (.recNat (.var (.there (.there .here)))
    (.lam (.lam (.app (.app tmHarmonicStep (.var .here)) (.var (.there (.there (.there .here))))))) (.var .here))))

/-- What HAomega extracts from `heatDiffusionStepD`: `λ left here right r. ...`. -/
def heatDiffusion : Tm [] (.arrow .rat (.arrow .rat (.arrow .rat (.arrow .rat .rat)))) :=
  .fst (extractClosed heatDiffusionStepD)

/-! `kmIter`, `expTaylor` and `harmonicTrajectory` take as arguments what HAomega's extraction needs as closed terms.
They are HAomega's operators, or are built from its step, and not the output of `extractClosed`. These are samples, not
proofs, that the two agree. -/

#guard (List.range 6).all fun n => kmIter.eval Env.nil (Q.ofNat 0) n == kmExtracted tmReflectUnit (.qnat .zero) n
#guard (List.range 6).all fun n => expTaylor.eval Env.nil n (Q.of 1 2) == expTaylorExtracted half n
#guard (List.range 6).all fun n =>
  harmonicTrajectory.eval Env.nil (Q.ofNat 1, Q.ofNat 0) (Q.of 1 2) n
    == harmonicTrajectoryExtracted (.pair (.qnat (.succ .zero)) (.qnat .zero)) half n

end Pilots
