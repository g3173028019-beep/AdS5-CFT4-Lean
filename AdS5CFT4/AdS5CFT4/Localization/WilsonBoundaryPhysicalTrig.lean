import AdS5CFT4.Localization.WilsonBoundaryPhysicalFold
/-! Real angular readout of the folded subtracted boundary limit.
On the positive-cosine half-circle a removable pole is canceled
before evaluating the actual primitive. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z z_ne z_cont)
open CuspLaurent (char)
def angle(s:ℝ):ℝ:=2*π*s
def gapAngle(s t:ℝ):ℝ:=angle t-angle s

lemma z_im(t:ℝ):(z t).im=Real.sin (angle t):=by
  unfold z char angle
  rw [Complex.exp_im,Complex.mul_re,Complex.mul_im]
  simp <;>ring

lemma z_ratio(s t:ℝ):z t/z s=z (t-s):=by
  unfold z char
  rw [←Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma y_re(s t:ℝ):((z (t-s))^2).re=Real.cos (gapAngle s t)^2-Real.sin (gapAngle s t)^2:=by
  have E:angle (t-s)=gapAngle s t:=by unfold gapAngle angle;ring
  rw [pow_two,Complex.mul_re,z_re,z_im,←angle,E]
  ring
lemma y_im(s t:ℝ):((z (t-s))^2).im=2*Real.sin (gapAngle s t)*Real.cos (gapAngle s t):=by
  have E:angle (t-s)=gapAngle s t:=by unfold gapAngle angle;ring
  rw [pow_two,Complex.mul_im,z_re,z_im,←angle,E]
  ring

lemma quotient_im(s t:ℝ)(N:Real.sin (gapAngle s t)≠0):
    (z t^2/(z s^2-z t^2)).im=Real.cos (gapAngle s t)/(2*Real.sin (gapAngle s t)):=by
  let y:ℂ:=z (t-s)^2
  have E:z t^2=z s^2*y:=by
    unfold y
    rw [←z_ratio,div_pow]
    field_simp [z_ne s]
  have F:z t^2/(z s^2-z t^2)=y/(1-y):=by
    rw [E,show z s^2-z s^2*y=z s^2*(1-y) by ring,mul_div_mul_left _ _ (pow_ne_zero _ (z_ne s))]
  have U:y.re=Real.cos (gapAngle s t)^2-Real.sin (gapAngle s t)^2:=y_re s t
  have V:y.im=2*Real.sin (gapAngle s t)*Real.cos (gapAngle s t):=y_im s t
  have Q:Complex.normSq (1-y)=4*Real.sin (gapAngle s t)^2:=by
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,U,V]
    have H:=Real.sin_sq_add_cos_sq (gapAngle s t)
    linear_combination (Real.cos (gapAngle s t)^2+Real.sin (gapAngle s t)^2-1)*H
  rw [F,Complex.div_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,U,V,Q]
  field_simp [N]
  <;>ring

lemma gap_bounds{s t:ℝ}(S:s∈Ioo 0 (1/4))(T:t∈Icc (-1/4) (1/4)):
    -π<gapAngle s t ∧ gapAngle s t<π:=by
  unfold gapAngle angle
  have Q:=Real.pi_pos
  constructor <;> nlinarith [mul_lt_mul_of_pos_left S.1 Q,mul_lt_mul_of_pos_left S.2 Q,
    mul_le_mul_of_nonneg_left T.1 Q.le,mul_le_mul_of_nonneg_left T.2 Q.le]

lemma gap_ne_sin{s t:ℝ}(S:s∈Ioo 0 (1/4))(T:t∈Icc (-1/4) (1/4))(N:t≠s):
    Real.sin (gapAngle s t)≠0:=by
  have H:=gap_bounds S T
  have E:gapAngle s t≠0:=by
    unfold gapAngle angle
    intro Z
    apply N
    nlinarith [Real.pi_pos]
  rcases lt_or_gt_of_ne E with G|G
  · have J:0< -gapAngle s t:=by linarith
    have K: -gapAngle s t<π:=by linarith [H.1]
    have F:=Real.sin_pos_of_pos_of_lt_pi J K
    rw [Real.sin_neg] at F
    linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi G H.2).ne'

lemma cosine_nonneg_quarter{t:ℝ}(T:t∈Icc (-1/4) (1/4)):
    0≤Real.cos (angle t):=by
  unfold angle
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left T.1 Real.pi_pos.le,mul_le_mul_of_nonneg_left T.2 Real.pi_pos.le]

lemma gap_cos_pos{s t:ℝ}(S:s∈Ioo 0 (1/4))(T:t∈Icc (-1/4) (1/4)):
    0<1+Real.cos (gapAngle s t):=by
  have H:=gap_bounds S T
  have Q:0<Real.cos (gapAngle s t/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [H.1],by linarith [H.2]⟩
  have J:Real.cos (gapAngle s t)=2*Real.cos (gapAngle s t/2)^2-1:=by
    nth_rewrite 1 [show gapAngle s t=2*(gapAngle s t/2) by ring]
    rw [Real.cos_two_mul]
  nlinarith [sq_pos_of_pos Q]

def regPhase(s t:ℝ):ℝ:=2*π*(Real.cos (angle s)*(-Real.sin (gapAngle s t)+Real.sin (gapAngle s t)/(1+Real.cos (gapAngle s t)))-
  Real.sin (angle s)*Real.cos (gapAngle s t))

lemma fold_read{s t:ℝ}(S:s∈Ioo 0 (1/4))(T:t∈Icc (-1/4) (1/4))(N:t≠s):
    (foldPhys s t).im=regPhase s t:=by
  have H:Real.sin (gapAngle s t)≠0:=gap_ne_sin S T N
  have C:=gap_cos_pos S T
  have A:physLimit s=4*π*Real.cos (angle s):=by unfold physLimit;rw [z_re,←angle,abs_of_nonneg (cosine_nonneg_quarter (by constructor <;> linarith [S.1,S.2]))]
  have B:physLimit t=4*π*Real.cos (angle t):=by unfold physLimit;rw [z_re,←angle,abs_of_nonneg (cosine_nonneg_quarter T)]
  unfold foldPhys
  rw [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_im,sub_self,mul_zero,zero_add,
    Complex.ofReal_re,Complex.ofReal_re,quotient_im s t H,A,B]
  have E:Real.cos (angle t)=Real.cos (angle s)*Real.cos (gapAngle s t)-Real.sin (angle s)*Real.sin (gapAngle s t):=by
    rw [←Real.cos_add]
    congr 1
    unfold gapAngle
    ring
  rw [E]
  unfold regPhase
  field_simp [H,C.ne']
  linear_combination (4*Real.cos (angle s)*Real.cos (gapAngle s t))*(Real.sin_sq_add_cos_sq (gapAngle s t))

#print axioms quotient_im
#print axioms fold_read
end AdS5CFT4.Localization.BoundaryDressing
