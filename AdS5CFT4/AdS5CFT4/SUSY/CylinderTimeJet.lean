import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! General actual harmonic rotor derivative for any real normed
space. Keeping the scalar derivative independent avoids large
matrix reducibility in the curved spinor applications. -/
noncomputable section
namespace AdS5CFT4.SUSY.Cylinder
open Real
theorem rotor_derivative {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (a t:ℝ)(v w:V):
 HasDerivAt (fun x:ℝ=>cos (a*x) • v+sin (a*x) • w)
 (a • (cos (a*t) • w-sin (a*t) • v)) t:=by
 have H:HasDerivAt (fun x:ℝ=>a*x) a t:=by simpa using (hasDerivAt_id' t).const_mul a
 have C:HasDerivAt (fun x:ℝ=>cos (a*x)) (-sin (a*t)*a) t:=H.cos
 have S:HasDerivAt (fun x:ℝ=>sin (a*x)) (cos (a*t)*a) t:=H.sin
 apply ((C.smul_const v).add (S.smul_const w)).congr_deriv
 rw [smul_sub,smul_smul,smul_smul,neg_mul,neg_smul,sub_eq_add_neg]
 module
#print axioms rotor_derivative
end AdS5CFT4.SUSY.Cylinder
