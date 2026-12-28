import AdS5CFT4.Perturbative.BESCuspHilbertOperator
import Mathlib.MeasureTheory.Integral.Prod
/-! # Genuine positivity of the even and odd Bessel integral operators.
Their actual positive feature measure is r dr on (0,1]. Fubini is
justified by absolute product integrability using L²(thermal)⊂L¹.
The Hilbert quadratic form is exactly the integral of the squared
real feature moment, including the infinite thermal interval. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def featureMeasure:Measure ℝ:=(volume.restrict (Ioc (0:ℝ) 1)).withDensity ENNReal.ofReal
instance feature_finite:IsFiniteMeasure featureMeasure:=by
  constructor
  unfold featureMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have E:∀ᵐ r:ℝ ∂volume.restrict (Ioc (0:ℝ) 1),ENNReal.ofReal r≤1:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r R
    exact (ENNReal.ofReal_le_ofReal R.2).trans_eq ENNReal.ofReal_one
  apply (lintegral_mono_ae E).trans_lt
  simp [lintegral_const,Real.volume_Ioc]
theorem feature_integral(f:ℝ→ℝ):
    (∫r,f r ∂featureMeasure)=∫r in (0:ℝ)..1,r*f r:=by
  unfold featureMeasure
  rw [intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
  have A:Measurable (ENNReal.ofReal:ℝ→ℝ≥0∞):=measurable_id.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul A (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r R
  rw [ENNReal.toReal_ofReal R.1.le,smul_eq_mul]
def featureMoment(φ:ℝ→ℝ→ℝ)(f:H)(r:ℝ):ℝ:=∫t,φ r t*f t ∂thermalMeasure
theorem featureMoment_L1(φ:ℝ→ℝ→ℝ)(C:Continuous (fun p:ℝ×ℝ=>φ p.1 p.2))
    (P:∀r t,|φ r t|≤1)(f:H)(r:ℝ):Integrable (fun t=>φ r t*f t) thermalMeasure:=by
  apply (H_L1 f).norm.mono'
    ((C.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply ae_of_all _
  intro t
  change ‖φ r t*f t‖≤‖f t‖
  rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f t)]
  exact (mul_le_mul_of_nonneg_right (P r t) (norm_nonneg _)).trans_eq (one_mul _)
theorem featureMoment_bound(φ:ℝ→ℝ→ℝ)(P:∀r t,|φ r t|≤1)(f:H)(r:ℝ):
    |featureMoment φ f r|≤massHalf*‖f‖:=by
  unfold featureMoment
  have E:∀ᵐ t ∂thermalMeasure,‖φ r t*f t‖≤‖f t‖:=by
    apply ae_of_all _
    intro t
    rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f t)]
    exact (mul_le_mul_of_nonneg_right (P r t) (norm_nonneg _)).trans_eq (one_mul _)
  have D:=norm_integral_le_of_norm_le (H_L1 f).norm E
  rw [Real.norm_eq_abs] at D
  exact D.trans (H_L1bound f)
theorem featureMoment_cont(φ:ℝ→ℝ→ℝ)(C:Continuous (fun p:ℝ×ℝ=>φ p.1 p.2))
    (P:∀r t,|φ r t|≤1)(f:H):Continuous (featureMoment φ f):=by
  unfold featureMoment
  apply MeasureTheory.continuous_of_dominated (bound:=fun t=>‖f t‖)
  · intro r;exact (featureMoment_L1 φ C P f r).aestronglyMeasurable
  · intro r;apply ae_of_all _
    intro t
    rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f t)]
    exact (mul_le_mul_of_nonneg_right (P r t) (norm_nonneg _)).trans_eq (one_mul _)
  · exact (H_L1 f).norm
  · apply ae_of_all _
    intro t
    exact (C.comp (continuous_id.prodMk continuous_const)).mul continuous_const
theorem feature_product_L1(φ:ℝ→ℝ→ℝ)(C:Continuous (fun p:ℝ×ℝ=>φ p.1 p.2))
    (P:∀r t,|φ r t|≤1)(f:H)(x:ℝ):
    Integrable (fun p:ℝ×ℝ=>φ p.2 x*φ p.2 p.1*f p.1) (thermalMeasure.prod featureMeasure):=by
  have D:Continuous (fun p:ℝ×ℝ=>φ p.2 x*φ p.2 p.1):=
    (C.comp (continuous_snd.prodMk continuous_const)).mul (C.comp (continuous_snd.prodMk continuous_fst))
  apply ((H_L1 f).norm.comp_fst featureMeasure).mono'
    (D.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_fst)
  apply ae_of_all _
  intro p
  change ‖φ p.2 x*φ p.2 p.1*f p.1‖≤‖f p.1‖
  rw [Real.norm_eq_abs,abs_mul,abs_mul,←Real.norm_eq_abs (f p.1)]
  have E:|φ p.2 x| * |φ p.2 p.1|≤1:=(mul_le_mul (P _ _) (P _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_right E (norm_nonneg _)).trans_eq (one_mul _)
theorem feature_apply(k:Kernel)(φ:ℝ→ℝ→ℝ)(C:Continuous (fun p:ℝ×ℝ=>φ p.1 p.2))
    (P:∀r t,|φ r t|≤1)(M:∀t s,k.run t s=∫r,φ r t*φ r s ∂featureMeasure)
    (f:H)(t:ℝ):
    Happly k f t=∫r,φ r t*featureMoment φ f r ∂featureMeasure:=by
  unfold Happly featureMoment
  simp_rw [M,←integral_mul_const]
  rw [integral_integral_swap (f:=fun s r=>φ r t*φ r s*f s) (feature_product_L1 φ C P f t)]
  simp_rw [mul_assoc,integral_const_mul]
theorem feature_gram_product_L1(φ:ℝ→ℝ→ℝ)(C:Continuous (fun p:ℝ×ℝ=>φ p.1 p.2))
    (P:∀r t,|φ r t|≤1)(f:H):
    Integrable (fun p:ℝ×ℝ=>φ p.2 p.1*featureMoment φ f p.2*f p.1) (thermalMeasure.prod featureMeasure):=by
  have D:Continuous (fun p:ℝ×ℝ=>φ p.2 p.1*featureMoment φ f p.2):=
    (C.comp (continuous_snd.prodMk continuous_fst)).mul ((featureMoment_cont φ C P f).comp continuous_snd)
  apply (((H_L1 f).norm.const_mul (massHalf*‖f‖)).comp_fst featureMeasure).mono'
    (D.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_fst)
  apply ae_of_all _
  intro p
  change ‖φ p.2 p.1*featureMoment φ f p.2*f p.1‖≤(massHalf*‖f‖)*‖f p.1‖
  rw [Real.norm_eq_abs,abs_mul,abs_mul,←Real.norm_eq_abs (f p.1)]
  have E:|φ p.2 p.1| * |featureMoment φ f p.2|≤massHalf*‖f‖:=
    (mul_le_mul (P _ _) (featureMoment_bound φ P f p.2) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  exact mul_le_mul_of_nonneg_right E (norm_nonneg _)
theorem feature_gram(k:Kernel)(φ:ℝ→ℝ→ℝ)(C:Continuous (fun p:ℝ×ℝ=>φ p.1 p.2))
    (P:∀r t,|φ r t|≤1)(M:∀t s,k.run t s=∫r,φ r t*φ r s ∂featureMeasure)
    (f:H):
    ⟪HOp k f,f⟫_ℝ=∫r,(featureMoment φ f r)^2 ∂featureMeasure:=by
  rw [MeasureTheory.L2.inner_def]
  have E:(∫t,⟪(HOp k f) t,f t⟫_ℝ ∂thermalMeasure)=∫t,Happly k f t*f t ∂thermalMeasure:=by
    apply integral_congr_ae
    filter_upwards [HOp_ae k f] with t T
    rw [T,Real.inner_apply]
  rw [E]
  simp_rw [feature_apply k φ C P M f,←integral_mul_const]
  rw [integral_integral_swap (feature_gram_product_L1 φ C P f)]
  apply integral_congr_ae
  apply ae_of_all _
  intro r
  change (∫t,φ r t*featureMoment φ f r*f t ∂thermalMeasure)=_
  rw [show (fun t=>φ r t*featureMoment φ f r*f t)=(fun t=>featureMoment φ f r*(φ r t*f t)) by funext t;ring,integral_const_mul]
  unfold featureMoment
  ring
def evenFeature(g r t:ℝ):ℝ:=bessel0 (g*r*t)
def oddFeature(g r t:ℝ):ℝ:=bessel1 (g*r*t)
theorem even_cont(g:ℝ):Continuous (fun p:ℝ×ℝ=>evenFeature g p.1 p.2):=continuous_bessel0.comp (by fun_prop)
theorem odd_cont(g:ℝ):Continuous (fun p:ℝ×ℝ=>oddFeature g p.1 p.2):=continuous_bessel1.comp (by fun_prop)
theorem actual_even_positive(g:ℝ)(f:H):0≤⟪HOp (evenKernel g) f,f⟫_ℝ:=by
  rw [feature_gram (evenKernel g) (evenFeature g) (even_cont g) (fun r t=>bessel0_bound _) (f:=f)]
  · exact integral_nonneg (fun _=>sq_nonneg _)
  · intro t s
    rw [feature_integral]
    unfold evenFeature evenKernel K0
    apply intervalIntegral.integral_congr
    intro r _
    ring
theorem actual_odd_positive(g:ℝ)(f:H):0≤⟪HOp (oddKernel g) f,f⟫_ℝ:=by
  rw [feature_gram (oddKernel g) (oddFeature g) (odd_cont g) (fun r t=>bessel1_bound _) (f:=f)]
  · exact integral_nonneg (fun _=>sq_nonneg _)
  · intro t s
    rw [feature_integral]
    unfold oddFeature oddKernel K1
    apply intervalIntegral.integral_congr
    intro r _
    ring
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_even_positive
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_odd_positive
