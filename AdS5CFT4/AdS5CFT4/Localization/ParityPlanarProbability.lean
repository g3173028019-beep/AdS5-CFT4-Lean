import AdS5CFT4.Localization.ParityPlanarContinuous
import AdS5CFT4.Localization.PlanarGapSemicircle
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
/-! Normalize the actual selected one-body spectral density to a
probability and push it by the true Wigner scale. The independently
proved bounded continuous convergence is exactly weak convergence.
The product limit follows by the general continuity of probability
products, not a further finite-rank independence assumption. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology ENNReal
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open OrientifoldWilson
def diagDensity(n e:ℕ)(x:ℝ):ℝ:=kernel (chosen e (n+2)) x x/(n+2:ℝ)
lemma diagDensity_nonneg(n e:ℕ)(x:ℝ):0≤diagDensity n e x:=
  div_nonneg (kernel_diag_nonneg _ _) (by positivity)
lemma diagDensity_meas(n e:ℕ):Measurable (diagDensity n e):=
  (kernel_diag_meas _).div_const _
lemma diagDensity_int(n e:ℕ):Integrable (diagDensity n e) stdGaussian:=
  (kernel_diag_integrable _).div_const _
lemma density_integral(n e:ℕ):(∫x:ℝ,diagDensity n e x ∂stdGaussian)=1:=by
  unfold diagDensity
  rw [integral_div,one_mass n _ (chosen_injective _ _)]
  field_simp
def rawLaw(n e:ℕ):Measure ℝ:=
  stdGaussian.withDensity (fun x↦ENNReal.ofReal (diagDensity n e x))
lemma rawLaw_mass(n e:ℕ):rawLaw n e Set.univ=1:=by
  unfold rawLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (diagDensity_int n e) (Filter.Eventually.of_forall (diagDensity_nonneg n e)),
    density_integral]
  simp
def rawProbability(n e:ℕ):ProbabilityMeasure ℝ:=⟨rawLaw n e,⟨rawLaw_mass n e⟩⟩
def scaleMap(n:ℕ)(x:ℝ):ℝ:=scale2 (n+2)*x
lemma scaleMap_meas(n:ℕ):Measurable (scaleMap n):=by unfold scaleMap;fun_prop
def scaledProbability(n e:ℕ):ProbabilityMeasure ℝ:=(rawProbability n e).map (scaleMap n)
def limitProbability:ProbabilityMeasure ℝ:=⟨PlanarGap.sphereMeasure,inferInstance⟩
lemma law_one_actual(n e:ℕ)(f:ℝ→ℝ)(F:Measurable f):
    (∫x:ℝ,f x ∂(scaledProbability n e:Measure ℝ))=parityMean (n+2) e f:=by
  change ∫x:ℝ,f x ∂(rawLaw n e).map (scaleMap n)=_
  rw [integral_map (scaleMap_meas n).aemeasurable F.aestronglyMeasurable]
  unfold rawLaw
  rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x:ℝ↦ENNReal.ofReal (diagDensity n e x)) from ENNReal.measurable_ofReal.comp (diagDensity_meas n e)) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (diagDensity_nonneg n e _),smul_eq_mul]
  unfold diagDensity scaleMap parityMean
  simp_rw [div_mul_eq_mul_div,mul_comm (kernel _ _ _) (f _)]
  rw [integral_div,Nat.cast_add,Nat.cast_ofNat]
theorem actual_weak_limit(e:ℕ)(E:e≤1):Tendsto (fun n:ℕ↦scaledProbability n e) atTop (𝓝 limitProbability):=by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp_rw [law_one_actual _ _ f f.continuous.measurable]
  change Tendsto (fun n:ℕ↦parityMean (n+2) e f) atTop (𝓝 (∫x:ℝ,f x ∂PlanarGap.sphereMeasure))
  rw [PlanarGap.sphere_integral]
  exact parity_continuous_limit e E f f.continuous (norm_nonneg _) (fun x↦by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
theorem actual_product_limit(e:ℕ)(E:e≤1):
    Tendsto (fun n:ℕ↦(scaledProbability n e).prod (scaledProbability n e)) atTop
      (𝓝 (limitProbability.prod limitProbability)):=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp ((actual_weak_limit e E).prodMk_nhds (actual_weak_limit e E))
lemma pair_law_actual(n e:ℕ)(f:ℝ×ℝ→ℝ)(F:Measurable f):
    (∫p:ℝ×ℝ,f p ∂((scaledProbability n e).prod (scaledProbability n e):Measure (ℝ×ℝ)))=
      (∫p:ℝ×ℝ,f (scaleMap n p.1,scaleMap n p.2)*
        (kernel (chosen e (n+2)) p.1 p.1*kernel (chosen e (n+2)) p.2 p.2) ∂stdGaussian.prod stdGaussian)/(n+2:ℝ)^2:=by
  unfold scaledProbability
  rw [ProbabilityMeasure.map_prod_map _ _ (scaleMap_meas n) (scaleMap_meas n)]
  change ∫p:ℝ×ℝ,f p ∂((rawLaw n e).prod (rawLaw n e)).map (Prod.map (scaleMap n) (scaleMap n))=_
  rw [integral_map (show AEMeasurable (Prod.map (scaleMap n) (scaleMap n)) _ by
    exact (Measurable.prodMap (scaleMap_meas n) (scaleMap_meas n)).aemeasurable) F.aestronglyMeasurable]
  unfold rawLaw
  rw [prod_withDensity (show Measurable (fun x:ℝ↦ENNReal.ofReal (diagDensity n e x)) from ENNReal.measurable_ofReal.comp (diagDensity_meas n e))
    (show Measurable (fun x:ℝ↦ENNReal.ofReal (diagDensity n e x)) from ENNReal.measurable_ofReal.comp (diagDensity_meas n e))]
  have A:Measurable (fun p:ℝ×ℝ↦ENNReal.ofReal (diagDensity n e p.1)*ENNReal.ofReal (diagDensity n e p.2)):=
    (ENNReal.measurable_ofReal.comp ((diagDensity_meas n e).comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp ((diagDensity_meas n e).comp measurable_snd))
  rw [integral_withDensity_eq_integral_toReal_smul A (Filter.Eventually.of_forall (fun p↦ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (diagDensity_nonneg n e _),smul_eq_mul,Prod.map_apply]
  unfold diagDensity
  rw [←integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p↦by
    change (kernel (chosen e (n+2)) p.1 p.1/(n+2:ℝ))*(kernel (chosen e (n+2)) p.2 p.2/(n+2:ℝ))*f (scaleMap n p.1,scaleMap n p.2)=_
    field_simp
    <;> ring)
#print axioms actual_product_limit
#print axioms pair_law_actual
end AdS5CFT4.Localization.SelectedJoint
