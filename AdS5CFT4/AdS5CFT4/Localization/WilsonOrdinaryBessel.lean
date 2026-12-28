import Mathlib
/-! Actual real cosine/sine representatives of ordinary Bessel
J0,J1 used in the planar localized Wilson mass correlator,
2405.10862 Eq.(5.6). Use the usual Schläfli integral
representation as the mathematical identification with the
standard Bessel notation. Instead of assuming large-x asymptotic
or the integrated J1²/x normalization, build the original
real arcsine probability and its actual derivatives under
integration. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOrdinaryBessel

def m:=volume.restrict (Ioo (-1:ℝ) 1)
def arc(y:ℝ):ℝ:=1/sqrt (1-y^2)
def w(y:ℝ):ℝ:=arc y/π
lemma arc_jet{y:ℝ}(Y:y∈Ioo (-1:ℝ) 1):HasDerivAt arcsin (arc y) y:=
  hasDerivAt_arcsin Y.1.ne' Y.2.ne
lemma arc_integrable:IntervalIntegrable arc volume (-1) 1:=by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g:=arcsin)
  · exact continuous_arcsin.continuousOn
  · simpa only [min_eq_left (by norm_num : (-1:ℝ)≤1),max_eq_right (by norm_num : (-1:ℝ)≤1)] using
      (fun _ Y↦arc_jet Y :∀y∈Ioo (-1:ℝ) 1,HasDerivAt arcsin (arc y) y)
  · intro y _
    unfold arc;positivity
theorem w_L1:Integrable w m:=by
  unfold m w
  have A:=((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1)).mp arc_integrable).mono_set Ioo_subset_Ioc_self
  exact A.div_const _
theorem w_mass:∫y,w y ∂m=1:=by
  unfold m w
  rw [integral_div,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ)≤1) continuous_arcsin.continuousOn
      (fun _ Y↦arc_jet Y) arc_integrable,arcsin_one,arcsin_neg_one]
  field_simp [pi_ne_zero]
  <;>ring
theorem w_nonneg(y:ℝ):0≤w y:=by unfold w arc;positivity
lemma abs_y{y:ℝ}(Y:y∈Ioo (-1:ℝ) 1):|y|≤1:=abs_le.mpr ⟨Y.1.le,Y.2.le⟩
lemma test_L1(f:ℝ→ℝ)(F:Measurable f)(B:∀y∈Ioo (-1:ℝ) 1,|f y|≤1):
    Integrable (fun y↦w y*f y) m:=by
  apply w_L1.mono' (show AEStronglyMeasurable _ _ from ((by unfold w arc;fun_prop : Measurable w).mul F).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with y Y
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (w_nonneg y)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (B y Y) (w_nonneg y)

def J0(x:ℝ):ℝ:=∫y,w y*cos (x*y) ∂m
def J1(x:ℝ):ℝ:=∫y,w y*(y*sin (x*y)) ∂m
def J1prime(x:ℝ):ℝ:=∫y,w y*(y^2*cos (x*y)) ∂m
theorem J0_zero:J0 0=1:=by simpa [J0] using w_mass
theorem J1_zero:J1 0=0:=by simp [J1]
lemma J0_L1(x:ℝ):Integrable (fun y↦w y*cos (x*y)) m:=test_L1 _ (by fun_prop) (fun _ _↦abs_cos_le_one _)
lemma J1_L1(x:ℝ):Integrable (fun y↦w y*(y*sin (x*y))) m:=by
  apply test_L1 _ (by fun_prop)
  intro y Y
  rw [abs_mul]
  exact mul_le_one₀ (abs_y Y) (abs_nonneg _) (abs_sin_le_one _)
lemma J1prime_L1(x:ℝ):Integrable (fun y↦w y*(y^2*cos (x*y))) m:=by
  apply test_L1 _ (by fun_prop)
  intro y Y
  rw [abs_mul,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_y Y)) (abs_nonneg _) (abs_cos_le_one _)
theorem J0_bound(x:ℝ):|J0 x|≤1:=by
  unfold J0
  rw [←Real.norm_eq_abs,←w_mass]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (J0_L1 x).norm w_L1 ?_)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w_nonneg y)]
  simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (x*y)) (w_nonneg y)
theorem J1_bound(x:ℝ):|J1 x|≤1:=by
  unfold J1
  rw [←Real.norm_eq_abs,←w_mass]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (J1_L1 x).norm w_L1 ?_)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with y Y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w_nonneg y),abs_mul]
  simpa using mul_le_mul_of_nonneg_left (mul_le_one₀ (abs_y Y) (abs_nonneg _) (abs_sin_le_one (x*y))) (w_nonneg y)
lemma w_meas:Measurable w:=by unfold w arc;fun_prop
lemma J0_local_jet(x y:ℝ):HasDerivAt (fun t↦w y*cos (t*y)) (-(w y*(y*sin (x*y)))) x:=by
  convert (((hasDerivAt_id x).mul_const y).cos).const_mul (w y) using 1
  · ext t
    simp only [id_eq]
  · simp only [id_eq,one_mul]
    ring
lemma J1_local_jet(x y:ℝ):HasDerivAt (fun t↦w y*(y*sin (t*y))) (w y*(y^2*cos (x*y))) x:=by
  convert ((((hasDerivAt_id x).mul_const y).sin).const_mul y).const_mul (w y) using 1
  · rfl
  · simp only [id_eq,one_mul]
    ring
theorem J0_jet(x:ℝ):HasDerivAt J0 (-J1 x) x:=by
  have B:∀ᵐ y:ℝ ∂m,∀t∈univ,‖-(w y*(y*sin (t*y)))‖≤w y:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with y Y
    intro t _
    rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg (w_nonneg y),abs_mul]
    simpa using mul_le_mul_of_nonneg_left (mul_le_one₀ (abs_y Y) (abs_nonneg _) (abs_sin_le_one (t*y))) (w_nonneg y)
  have D:HasDerivAt J0 (∫y,-(w y*(y*sin (x*y))) ∂m) x:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun t y↦w y*cos (t*y)) (F':=fun t y↦-(w y*(y*sin (t*y))))
      univ_mem (Eventually.of_forall fun t↦(w_meas.mul (by fun_prop)).aestronglyMeasurable)
      (J0_L1 x) (J1_L1 x).neg.aestronglyMeasurable B w_L1
      (Eventually.of_forall fun y t _↦J0_local_jet t y)).2
  rwa [integral_neg,←J1] at D
theorem J1_jet(x:ℝ):HasDerivAt J1 (J1prime x) x:=by
  have B:∀ᵐ y:ℝ ∂m,∀t∈univ,‖w y*(y^2*cos (t*y))‖≤w y:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with y Y
    intro t _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w_nonneg y),abs_mul,abs_pow]
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_one₀ (pow_le_one₀ (n:=2) (abs_nonneg _) (abs_y Y)) (abs_nonneg _) (abs_cos_le_one (t*y))) (w_nonneg y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t y↦w y*(y*sin (t*y))) (F':=fun t y↦w y*(y^2*cos (t*y)))
    univ_mem (Eventually.of_forall fun t↦(w_meas.mul (by fun_prop)).aestronglyMeasurable)
    (J1_L1 x) (J1prime_L1 x).aestronglyMeasurable B w_L1
    (Eventually.of_forall fun y t _↦J1_local_jet t y)).2
#print axioms w_mass
#print axioms J0_jet
#print axioms J1_jet
end AdS5CFT4.Localization.WilsonOrdinaryBessel
