import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
/-! Scalar / colour-entry Jacobians in the local Janus
rescaled X,Y and half-angle spinor transport. Independent
of any finite-matrix norm conversion. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Real
theorem actual_cos_rescale (ψ:ℝ→ℝ)(f:ℝ→ℂ){y p:ℝ}{df:ℂ}
 (H:HasDerivAt ψ p y)(F:HasDerivAt f df y):
 HasDerivAt (fun t=>cos (ψ t) • f t)
 (cos (ψ y) • df-(p*sin (ψ y)) • f y) y:=by
 have E:=((Real.hasDerivAt_cos (ψ y)).comp y H).smul F
 change HasDerivAt _ (cos (ψ y) • df+(-sin (ψ y)*p) • f y) y at E
 rw [show -sin (ψ y)*p= -(p*sin (ψ y)) by ring,neg_smul,←sub_eq_add_neg] at E
 exact E
theorem actual_sin_rescale (ψ:ℝ→ℝ)(f:ℝ→ℂ){y p:ℝ}{df:ℂ}
 (H:HasDerivAt ψ p y)(F:HasDerivAt f df y):
 HasDerivAt (fun t=>sin (ψ t) • f t)
 (sin (ψ y) • df+(p*cos (ψ y)) • f y) y:=by
 have E:=((Real.hasDerivAt_sin (ψ y)).comp y H).smul F
 change HasDerivAt _ (sin (ψ y) • df+(cos (ψ y)*p) • f y) y at E
 rw [mul_comm (cos (ψ y)) p] at E
 exact E
#print axioms actual_cos_rescale
#print axioms actual_sin_rescale
end AdS5CFT4.SUSY.IIBSpin.Janus
