import AdS5CFT4.Protected.UpliftHessianGeodesic
import AdS5CFT4.Protected.UpliftUnimodularCurrent
import Mathlib.Analysis.Calculus.MeanValue
/-! # The exponential perturbations really stay inside the unimodular coset
Integrating the actual Jacobi derivative of a matrix exponential gives the
determinant for general real 6×6 generators, without simultaneous
diagonalization. For traceless symmetric physical fields this proves volume
preservation along the entire (not just formal-jet) perturbation path. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open BigOperators Matrix NormedSpace
open scoped Matrix.Norms.Operator
attribute [local irreducible] Matrix.detRowAlternating
set_option backward.isDefEq.respectTransparency false
def entryCL (i j:Axis):Mat→L[ℝ]ℝ:=
  ({toFun:=fun A=>A i j, map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}:Mat→ₗ[ℝ]ℝ).toContinuousLinearMap
lemma entryDeriv {F:ℝ→Mat} {Q:Mat} {r:ℝ} (h:HasDerivAt F Q r) (i j:Axis):
    HasDerivAt (fun s=>F s i j) (Q i j) r:=(entryCL i j).hasFDerivAt.comp_hasDerivAt r h
lemma volume_ODE {T:Mat} (u:IsUnit T) (X:Mat) (r:ℝ):
    HasDerivAt (fun t=>(geodesic T X t).det) ((geodesic T X r).det*X.trace) r:=by
  have E:=geodesic_deriv T X r
  have unit:IsUnit (geodesic T X r).det:=(isUnit_iff_isUnit_det _).mp (u.mul (Matrix.isUnit_exp (r • X)))
  have V:dotT (geodesic T X) r=geodesic T X r*X:=by ext i j;exact (entryDeriv E i j).deriv
  have J:=jacobi _ (fun i j=>(entryDeriv E i j).differentiableAt) unit.ne_zero
  rwa [V,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit,one_mul] at J
theorem geometric_volume {T:Mat} (u:IsUnit T) (X:Mat) (r:ℝ):
    (geodesic T X r).det=T.det*Real.exp (r*X.trace):=by
  let f:ℝ→ℝ:=fun s=>(geodesic T X s).det*Real.exp (-(s*X.trace))
  have F (t:ℝ):HasDerivAt f 0 t:=by
    have d:=((hasDerivAt_id t).mul_const X.trace).neg.exp
    change HasDerivAt (fun s=>(geodesic T X s).det*Real.exp (-(s*X.trace))) 0 t
    convert (volume_ODE u X t).fun_mul d using 1 <;> first | rfl | simp only [id_eq, one_mul];ring
  have z:=is_const_of_deriv_eq_zero (fun t=>(F t).differentiableAt) (fun t=>(F t).deriv) r 0
  simpa [f,geodesic,Real.exp_neg,←div_eq_mul_inv, div_eq_iff (Real.exp_ne_zero _)] using z
theorem genuine_unimodular {T:Mat} (h:T.det=1) (X:Mat) (z:X.trace=0) (r:ℝ):
    (geodesic T X r).det=1:=by
  have u:IsUnit T:=(isUnit_iff_isUnit_det _).2 (h.symm ▸ isUnit_one)
  rw [geometric_volume u X r,z,mul_zero,Real.exp_zero,h,mul_one]
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.geometric_volume
