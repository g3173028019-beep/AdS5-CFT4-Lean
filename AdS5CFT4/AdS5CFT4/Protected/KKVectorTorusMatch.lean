import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic
/-! Recovery of the selected SO(6) hook / SU(4) weight, not the entire
interacting supermultiplet. The defining representation and the
antisymmetric two-index scalar action are genuine matrix operations.
The torus is taken inside SU(4), so q₀q₁q₂q₃=1. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Matrix
abbrev Four:=Fin 4
def sixAction(q:Four→ℂ)(X:Matrix Four Four ℂ):Matrix Four Four ℂ:=
 diagonal q*X*(diagonal q).transpose
lemma actual_component(q:Four→ℂ)(X:Matrix Four Four ℂ)(a b:Four):
 sixAction q X a b=q a*q b*X a b:=by
 rw [sixAction,diagonal_transpose,mul_diagonal,diagonal_mul];ring
/-- One of the light geometric hook components, w^ℓ(w dz−z dw).
w is the 01 scalar coordinate and z the 02 coordinate, each in Λ²4. -/
def geometric(ℓ:ℕ)(w z dw dz:ℂ):ℂ:=w^ℓ*(w*dz-z*dw)
theorem geometry_weight(ℓ:ℕ)(q:Four→ℂ)(X DX:Matrix Four Four ℂ):
 geometric ℓ (sixAction q X 0 1) (sixAction q X 0 2)
  (sixAction q DX 0 1) (sixAction q DX 0 2)=
 (q 0*q 1)^(ℓ+1)*(q 0*q 2)*geometric ℓ (X 0 1) (X 0 2) (DX 0 1) (DX 0 2):=by
 simp only [actual_component,geometric,mul_pow,pow_succ];ring
/-- Two gaugino helicity components, one fundamental and one
antifundamental root, with ℓ spectators. The free representation
assignment is a physical input, and q⁻¹ is the actual anti-fundamental
torus action. -/
def geometricCharacter(ℓ:ℕ)(q:Four→ℂ):ℂ:=(q 0*q 1)^ℓ*(q 0*q 1)*(q 0*q 2)
-- This chosen pair of free letters carries q₀/q₃ and the ℓ spectators carry q₀q₁.
def physicalLetterCharacter(ℓ:ℕ)(q:Four→ℂ):ℂ:=(q 0*q 1)^ℓ*q 0/(q 3)
theorem same_character(ℓ:ℕ)(q:Four→ℂ)(hq:q 0*q 1*q 2*q 3=1):
 physicalLetterCharacter ℓ q=geometricCharacter ℓ q:=by
 unfold physicalLetterCharacter geometricCharacter
 have h:q 3≠0:=by intro hz;rw [hz,mul_zero] at hq;norm_num at hq
 field_simp [h]
 linear_combination -(q 0*q 1)^ℓ*q 0*hq
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.geometry_weight
#print axioms AdS5CFT4.Protected.KK.RVector.same_character
