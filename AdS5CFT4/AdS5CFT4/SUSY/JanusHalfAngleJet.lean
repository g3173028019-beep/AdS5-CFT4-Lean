import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
/-! Scalar / colour-entry Jacobians in the local Janus
rescaled X,Y and half-angle spinor transport. Independent
of any finite-matrix norm conversion. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Real
theorem actual_half_angle (ψ:ℝ→ℝ){y p:ℝ}(H:HasDerivAt ψ p y)(A B:ℂ):
 HasDerivAt (fun t=>cos (ψ t/2) • A-sin (ψ t/2) • B)
 ((-sin (ψ y/2)*(p/2)) • A-(cos (ψ y/2)*(p/2)) • B) y:=by
 have E:=((Real.hasDerivAt_cos (ψ y/2)).comp y (H.div_const 2)).smul_const A
 have F:=((Real.hasDerivAt_sin (ψ y/2)).comp y (H.div_const 2)).smul_const B
 exact E.sub F
#print axioms actual_half_angle
end AdS5CFT4.SUSY.IIBSpin.Janus
