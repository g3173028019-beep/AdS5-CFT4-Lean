import AdS5CFT4.Localization.DefectBootstrapKernels
/-! True absolute Lebesgue integrability of both physical long-block
weights for every real Δ>1, including the singular x→0 endpoint.
The strictly signed integral comparison is independent of numerical
QSC or a formal derivative expansion. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace AdS5CFT4.Localization.DefectBootstrap

def half:Set ℝ:=Ioo 0 (1/2)
abbrev μ:Measure ℝ:=volume.restrict half
def I1(Δ:ℝ):ℝ:=∫x,K1 Δ x ∂μ
def I2(Δ:ℝ):ℝ:=∫x,K2 Δ x ∂μ

theorem half_measurable:MeasurableSet half:=measurableSet_Ioo
theorem K2_measurable{Δ:ℝ}(D:1<Δ):Measurable (K2 Δ):=by
  have R:Measurable (fun x:ℝ↦x^(Δ+1)) := (Real.continuous_rpow_const (by linarith : 0≤Δ+1)).measurable
  have A:Measurable (fun x:ℝ↦2*x-1):=(continuous_const.mul continuous_id |>.sub continuous_const).measurable
  have B:Measurable (fun x:ℝ↦x^2):=(continuous_id.pow 2).measurable
  unfold K2 long
  exact (((R.neg.div_const _).mul (H_measurable Δ)).mul A).div B

theorem K2_int{Δ:ℝ}(D:1<Δ):Integrable (K2 Δ) μ:=by
  have R:Integrable (fun x:ℝ↦x^(Δ-1)) μ:=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1/2 by norm_num)).mpr (by linarith)
  apply (R.const_mul (H Δ (1/2)/(Δ-1))).mono' (K2_measurable D).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  simpa [Real.norm_eq_abs] using K2_envelope D X.1 X.2

theorem K1_int{Δ:ℝ}(D:1<Δ):Integrable (K1 Δ) μ:=by
  have R:Integrable (fun x:ℝ↦x^(Δ-2)) μ:=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1/2 by norm_num)).mpr (by linarith)
  have M:Measurable (fun x:ℝ↦ -weight x*K2 Δ x):=
    (show Measurable (fun x:ℝ↦ -weight x) from by unfold weight;fun_prop).mul (K2_measurable D)
  have I:Integrable (fun x:ℝ↦ -weight x*K2 Δ x) μ:=by
    apply (R.const_mul (2*H Δ (1/2)/(Δ-1))).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    rw [Real.norm_eq_abs,←K1_weight X.1 (by linarith [X.2])]
    exact K1_envelope D X.1 X.2
  apply I.congr
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  exact (K1_weight X.1 (by linarith [X.2])).symm

theorem positive_integral_half(f:ℝ→ℝ)(I:Integrable f μ)(P:∀x∈half,0<f x):
    0<∫x,f x ∂μ:=by
  have A:∀ᵐx ∂μ,0<f x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    exact P x X
  apply (integral_pos_iff_support_of_nonneg_ae (A.mono (fun _ H↦H.le)) I).2
  have E:Function.support f=ᵐ[μ] univ:=by
    filter_upwards [A] with x X
    simp [Function.support,X.ne']
  rw [measure_congr E]
  change 0<(volume.restrict half) univ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  unfold half
  rw [Real.volume_Ioo]
  norm_num

theorem I2_positive{Δ:ℝ}(D:1<Δ):0<I2 Δ:=
  positive_integral_half _ (K2_int D) (fun x X↦K2_pos D X.1 X.2)

theorem strict_integrated_cone{Δ:ℝ}(D:1<Δ):3*I2 Δ< -I1 Δ:=by
  have I:Integrable (fun x:ℝ↦ -K1 Δ x-3*K2 Δ x) μ:=
    (K1_int D).neg.sub ((K2_int D).const_mul 3)
  have P(x:ℝ)(X:x∈half):0< -K1 Δ x-3*K2 Δ x:=by
    rw [K1_weight X.1 (by linarith [X.2]),neg_mul,neg_neg]
    have E:=mul_pos (sub_pos.mpr (weight_strict X.1 X.2)) (K2_pos D X.1 X.2)
    linarith only [E]
  have A:=positive_integral_half _ I P
  have Ineg:Integrable (fun x:ℝ↦ -K1 Δ x) μ:=(K1_int D).neg
  rw [integral_sub Ineg ((K2_int D).const_mul 3),integral_neg,integral_const_mul] at A
  unfold I1 I2
  linarith

#print axioms K1_int
#print axioms K2_int
#print axioms strict_integrated_cone
end AdS5CFT4.Localization.DefectBootstrap
