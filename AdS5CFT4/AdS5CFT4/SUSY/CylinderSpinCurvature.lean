import AdS5CFT4.SUSY.CylinderCKSComplete
/-! Actual selected spatial spin curvature of round R×S³.
The spin connection is position-independent in the global
left frame; the noncoordinate frame bracket must be kept. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
open AdS5CFT4.SUSY.Cylinder
theorem actual_bracket01(R:ℝ)(q:H):
 VectorField.lieBracket ℝ (atRadius R true 0) (atRadius R true 1) q=
 (2/R) • atRadius R true 2 q:=by
 rw [VectorField.lieBracket,radius_derivative,radius_derivative,←smul_sub]
 change (R⁻¹)^2 • VectorField.lieBracket ℝ (frame 0) (frame 1) q=_
 rw [frame_lie_bracket]
 simp [Fin.sum_univ_three,eps,atRadius,body,smul_smul]
 congr 1
 rw [div_eq_mul_inv,pow_two];ring
lemma actual_spinJ(R:ℝ)(h:R≠0){q:H}(hq:‖q‖=1)(i:Fin 3):
 trueSpin R q i=(alphaR R:ℂ) • J i:=by
 rw [true_spin R h hq]
 unfold alphaL alphaR J
 rw [smul_neg,←neg_smul]
 congr 1
 exact_mod_cast (show -1/(2*R)= -(1/(2*R)) by ring)
def curvature01(R:ℝ)(q:H):M32:=
 trueSpin R q 0*trueSpin R q 1-trueSpin R q 1*trueSpin R q 0-
 ((2/R:ℝ):ℂ) • trueSpin R q 2
theorem actual_curvature01(R:ℝ)(h:R≠0){q:H}(hq:‖q‖=1):
 curvature01 R q=((1/(2*R^2):ℝ):ℂ) • (sp 0*sp 1):=by
 unfold curvature01
 rw [actual_spinJ R h hq,actual_spinJ R h hq,actual_spinJ R h hq]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,J01,J10,J2,smul_neg]
 calc
  _=(((2:ℂ)/(R:ℂ))*(alphaR R:ℂ)-2*(alphaR R:ℂ)^2) • (sp 0*sp 1):=by
   push_cast;module
  _=_:=by
   congr 1
   unfold alphaR
   push_cast
   field_simp [show (R:ℂ)≠0 by exact_mod_cast h] <;>ring
#print axioms actual_bracket01
#print axioms actual_curvature01
end AdS5CFT4.SUSY.IIBSpin.Cylinder
