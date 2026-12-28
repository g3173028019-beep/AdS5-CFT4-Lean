import AdS5CFT4.SUSY.OTOCStripMap
/-! Exact unit-disk re-centering and derivative used for the
Schwarz estimate of a normalized thermal correlation. -/
noncomputable section
open Complex Set Metric
open scoped ComplexConjugate
namespace AdS5CFT4.SUSY.OTOC
set_option backward.isDefEq.respectTransparency false

def diskCenter(a w:ℂ):ℂ:=(w-a)/(1-conj a*w)

lemma disk_den {a w:ℂ}(ha:‖a‖<1)(hw:‖w‖≤1):1-conj a*w≠0:=by
  have H:‖conj a*w‖<1:=by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hw).trans_lt ha
  intro h
  have he:conj a*w=1:=by linear_combination -h
  simp [he] at H

theorem disk_sq_identity(a w:ℂ):
    ‖1-conj a*w‖^2-‖w-a‖^2=(1-‖a‖^2)*(1-‖w‖^2):=by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem disk_bound {a w:ℂ}(ha:‖a‖<1)(hw:‖w‖≤1):‖diskCenter a w‖≤1:=by
  have H:=disk_sq_identity a w
  have h₁:0≤1-‖a‖^2:=by nlinarith [norm_nonneg a]
  have h₂:0≤1-‖w‖^2:=by nlinarith [norm_nonneg w]
  have he:‖w-a‖≤‖1-conj a*w‖:=by
    nlinarith [mul_nonneg h₁ h₂,norm_nonneg (w-a),norm_nonneg (1-conj a*w)]
  unfold diskCenter
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr (disk_den ha hw))).mpr he

lemma disk_center_self(a:ℂ):diskCenter a a=0:=by simp [diskCenter]

theorem disk_diff {a w:ℂ}(ha:‖a‖<1)(hw:‖w‖≤1):
    DifferentiableAt ℂ (diskCenter a) w:=by
  have H:=((hasDerivAt_id' w).sub_const a).div
    (((hasDerivAt_id' w).const_mul (conj a)).const_sub 1) (disk_den ha hw)
  exact H.differentiableAt

theorem disk_deriv {a:ℂ}(ha:‖a‖<1):
    HasDerivAt (diskCenter a) (((1-‖a‖^2:ℝ):ℂ)⁻¹) a:=by
  have hn:=disk_den ha ha.le
  have H:=((hasDerivAt_id' a).sub_const a).div
    (((hasDerivAt_id' a).const_mul (conj a)).const_sub 1) hn
  unfold diskCenter
  convert H using 1
  simp only [id,one_mul,mul_one,sub_self,zero_mul,sub_zero]
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at hn ⊢
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  field_simp [hn]

#print axioms disk_sq_identity
#print axioms disk_bound
#print axioms disk_deriv
end AdS5CFT4.SUSY.OTOC
