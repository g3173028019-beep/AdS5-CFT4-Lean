import AdS5CFT4.Localization.WilsonBoundaryPhysicalTrig
/-! The folded limit is integrated with a regular primitive on
the actual positive-cosine half-interval. No principal-value
prescription or unspecified imaginary logarithmic branch. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def phasePrim(s t:ℝ):ℝ:=Real.cos (angle s)*(Real.cos (gapAngle s t)-Real.log (1+Real.cos (gapAngle s t)))-
  Real.sin (angle s)*Real.sin (gapAngle s t)

lemma phasePrim_D{s t:ℝ}(S:s∈Ioo 0 (1/4))(T:t∈Icc (-1/4) (1/4)):
    HasDerivAt (phasePrim s) (regPhase s t) t:=by
  have H:HasDerivAt (gapAngle s) (2*π) t:=by
    unfold gapAngle angle
    simpa using ((hasDerivAt_id' t).const_mul (2*π)).sub_const (2*π*s)
  have U:=H.cos
  have V:=H.sin
  have J:HasDerivAt (fun t=>1+Real.cos (gapAngle s t)) (-Real.sin (gapAngle s t)*(2*π)) t:=U.const_add 1
  have K:=J.log (gap_cos_pos S T).ne'
  unfold phasePrim regPhase
  convert ((U.sub K).const_mul (Real.cos (angle s))).sub (V.const_mul (Real.sin (angle s))) using 1
  ring

lemma regPhase_cont{s:ℝ}(S:s∈Ioo 0 (1/4)):
    ContinuousOn (regPhase s) (Icc (-1/4) (1/4)):=by
  have C:Continuous (fun t=>gapAngle s t):=by unfold gapAngle angle;fun_prop
  have U:=Real.continuous_cos.comp C
  have V:=Real.continuous_sin.comp C
  have J:ContinuousOn (fun t=>Real.sin (gapAngle s t)/(1+Real.cos (gapAngle s t))) (Icc (-1/4) (1/4)):=
    V.continuousOn.div ((continuous_const.add U).continuousOn) (fun t T=>(gap_cos_pos S T).ne')
  unfold regPhase
  exact continuousOn_const.mul ((continuousOn_const.mul (V.neg.continuousOn.add J)).sub ((continuous_const.mul U).continuousOn))

lemma actual_regPhase{s:ℝ}(S:s∈Ioo 0 (1/4)):
    (∫t in (-1/4:ℝ)..1/4,(foldPhys s t).im)=phasePrim s (1/4)-phasePrim s (-1/4):=by
  have H:(∫t in (-1/4:ℝ)..1/4,(foldPhys s t).im)=∫t in (-1/4:ℝ)..1/4,regPhase s t:=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne s] with t N T
    rw [uIoc_of_le (by norm_num : (-1/4:ℝ)≤1/4)] at T
    exact fold_read S (Ioc_subset_Icc_self T) N
  rw [H]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t T
    rw [uIcc_of_le (by norm_num : (-1/4:ℝ)≤1/4)] at T
    exact phasePrim_D S T
  · have C:=regPhase_cont S
    rw [←uIcc_of_le (by norm_num : (-1/4:ℝ)≤1/4)] at C
    exact C.intervalIntegrable

lemma angle_bounds{s:ℝ}(S:s∈Ioo 0 (1/4)):0<angle s ∧ angle s<π/2:=by
  unfold angle
  constructor
  · positivity [S.1]
  · nlinarith [mul_lt_mul_of_pos_left S.2 Real.pi_pos]
lemma angleCos_pos{s:ℝ}(S:s∈Ioo 0 (1/4)):0<Real.cos (angle s):=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ (angle_bounds S).1,Real.pi_pos],(angle_bounds S).2⟩
lemma sin_ratio_pos{s:ℝ}(S:s∈Ioo 0 (1/4)):0<1-Real.sin (angle s) ∧ 0<1+Real.sin (angle s):=by
  have H:=angleCos_pos S
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq (angle s),sq_pos_of_pos H,Real.sin_le_one (angle s),Real.neg_one_le_sin (angle s)]

lemma primitive_difference{s:ℝ}(S:s∈Ioo 0 (1/4)):
    phasePrim s (1/4)-phasePrim s (-1/4)=
      Real.cos (angle s)*Real.log ((1-Real.sin (angle s))/(1+Real.sin (angle s))):=by
  have A:gapAngle s (1/4)=π/2-angle s:=by unfold gapAngle angle;ring
  have B:gapAngle s (-1/4)= -(π/2+angle s):=by unfold gapAngle angle;ring
  have H:=sin_ratio_pos S
  unfold phasePrim
  rw [A,B,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,
    Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two,
    Real.log_div H.1.ne' H.2.ne']
  simp
  ring

theorem physical_im_value{s:ℝ}(S:s∈Ioo 0 (1/4)):
    (∫t,limPhys s t ∂SchurGas.circle).im=
      2*Real.cos (angle s)*Real.log ((1-Real.sin (angle s))/(1+Real.sin (angle s))):=by
  rw [true_half_fold,actual_regPhase S,primitive_difference S]
  ring

#print axioms physical_im_value
end AdS5CFT4.Localization.BoundaryDressing
