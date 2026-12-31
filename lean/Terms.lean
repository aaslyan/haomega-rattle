import HAomega.SquareRoot
import HAomega.DerivFTC
import HAomega.ExtractedEngines

/-!
# The engines of milestone 1

Each is a closed term of HAomega, applied to its operators. `lake`-free usage is in `scripts/emit.sh`.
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

end Pilots
