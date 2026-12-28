import AdS5CFT4.Protected.HopfCPVolume
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual local CP² Kähler metric from complex Hessian of
log S, and actual Hermitian determinant. The standard geometric
Kähler Ricci identity is explicitly used only after these are
checked: in the ds²=h_{i j̄}dz_i d z̄_j real convention,
Ric_real=−2·(complex Hessian log det h). This is not a global
Levi-Civita or topology construction. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real Matrix

def logPotential(u:U):ℝ:=log (S u)
def logGrad(u v:U):ℝ:=2*d4 u v/S u
def logHess(u v z:U):ℝ:=2*d4 v z/S u-4*d4 u v*d4 u z/(S u)^2
lemma actual_log_jet(u v:U):HasDerivAt (fun t:ℝ=>logPotential (u+t • v)) (logGrad u v) 0:=by
  have H:S (u+(0:ℝ) • v)≠0:=by simpa using (S_pos u).ne'
  convert (S_jet u v).log H using 1 <;> simp [logPotential,logGrad,zero_smul]
lemma actual_log_hessian(u v z:U):HasDerivAt (fun t:ℝ=>logGrad (u+t • v) z) (logHess u v z) 0:=by
  have I:HasDerivAt (fun t:ℝ=>d4 (u+t • v) z) (d4 v z) 0:=by
    simp_rw [d4_addLinear];simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d4 v z)).const_add (d4 u z)
  have H:S (u+(0:ℝ) • v)≠0:=by simpa using (S_pos u).ne'
  convert (I.const_mul 2).fun_div (S_jet u v) H using 1 <;> simp [logHess,logGrad,zero_smul] <;> field_simp [(S_pos u).ne'] <;> ring
lemma J4_form(u v:U):d4 u (J4 v)= -d4 (J4 u) v:=by linarith [J4_skew u v]
theorem actual_Kahler_potential(u v z:U):
    (logHess u v z+logHess u (J4 v) (J4 z))/4=fs u v z:=by
  unfold logHess fs
  rw [J4_orth,J4_form u v,J4_form u z];ring
lemma fs_J_compatibility(u v z:U):fs u (J4 v) (J4 z)=fs u v z:=by
  unfold fs;rw [J4_orth,J4_form u v,J4_form u z,J4_orth,J4_orth];ring

def fsHermitian(u:U):Matrix (Fin 2) (Fin 2) ℂ:=!![
  (fs u (basisU 0) (basisU 0):ℂ),(fs u (basisU 0) (basisU 2):ℂ)-Complex.I*fs u (basisU 0) (basisU 3);
  (fs u (basisU 0) (basisU 2):ℂ)+Complex.I*fs u (basisU 0) (basisU 3),(fs u (basisU 2) (basisU 2):ℂ)]
lemma fs00(u:U):fs u (basisU 0) (basisU 0)=(1+u 2^2+u 3^2)/(S u)^2:=by
  unfold fs basisU; simp [d4,J4,Fin.sum_univ_succ]
  field_simp [(S_pos u).ne'];unfold S d4;simp [Fin.sum_univ_succ];ring
lemma fs22(u:U):fs u (basisU 2) (basisU 2)=(1+u 0^2+u 1^2)/(S u)^2:=by
  unfold fs basisU;simp [d4,J4,Fin.sum_univ_succ]
  field_simp [(S_pos u).ne'];unfold S d4;simp [Fin.sum_univ_succ];ring
lemma fs02(u:U):fs u (basisU 0) (basisU 2)=-(u 0*u 2+u 1*u 3)/(S u)^2:=by
  unfold fs basisU;simp [d4,J4,Fin.sum_univ_succ];ring
lemma fs03(u:U):fs u (basisU 0) (basisU 3)=-(u 0*u 3-u 1*u 2)/(S u)^2:=by
  unfold fs basisU;simp [d4,J4,Fin.sum_univ_succ];ring
lemma Hermitian_det_real(u:U):(fsHermitian u).det=
    ((fs u (basisU 0) (basisU 0)*fs u (basisU 2) (basisU 2)-
      (fs u (basisU 0) (basisU 2))^2-(fs u (basisU 0) (basisU 3))^2:ℝ):ℂ):=by
  rw [Matrix.det_fin_two]
  simp [fsHermitian]
  push_cast
  have H:∀(c d:ℂ),(c-Complex.I*d)*(c+Complex.I*d)=c^2+d^2:=by
    intro c d
    calc _=c^2-(Complex.I*d)^2:=by ring
         _=_:=by rw [mul_pow,Complex.I_sq];ring
  rw [H]
  ring
lemma actual_Hermitian_det(u:U):(fsHermitian u).det=((S u)⁻¹^3:ℝ):=by
  rw [Hermitian_det_real]
  congr 1
  rw [fs00,fs22,fs02,fs03]
  field_simp [(S_pos u).ne']
  unfold S d4;simp [Fin.sum_univ_succ];ring

def logMetricDet(u:U):ℝ:=log ((fsHermitian u).det.re)
lemma actual_log_det(u:U):logMetricDet u= -3*logPotential u:=by
  unfold logMetricDet logPotential
  rw [actual_Hermitian_det,Complex.ofReal_re,Real.log_pow,Real.log_inv];ring
lemma actual_log_det_gradient(u v:U):HasDerivAt (fun t:ℝ=>logMetricDet (u+t • v)) (-3*logGrad u v) 0:=by
  simp_rw [actual_log_det]
  exact (actual_log_jet u v).const_mul (-3)
lemma actual_log_det_Hessian(u v z:U):
    HasDerivAt (fun t:ℝ=> -3*logGrad (u+t • v) z) (-3*logHess u v z) 0:=(actual_log_hessian u v z).const_mul (-3)

def KahlerRicciFormula(u v z:U):ℝ:= -2*((-3*logHess u v z-3*logHess u (J4 v) (J4 z))/4)
theorem Einstein_CP2_from_Kahler(u v z:U):KahlerRicciFormula u v z=6*fs u v z:=by
  unfold KahlerRicciFormula;linear_combination 6*actual_Kahler_potential u v z
#print axioms actual_Kahler_potential
#print axioms actual_Hermitian_det
#print axioms actual_log_det_Hessian
#print axioms Einstein_CP2_from_Kahler
end AdS5CFT4.Protected.HopfT
