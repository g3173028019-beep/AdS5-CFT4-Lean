import AdS5CFT4.Localization.Semicircle
/-! # Literal semicircle probability and two-particle gap measure
This produces a true compactly supported probability measure from
the prior physical planar density. The eventual moment convergence
uses this actual measure rather than prescribing a target list.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal
namespace AdS5CFT4.Localization.PlanarGap
def density(x:ℝ):ℝ:=sqrt (4-x^2)/(2*π)
def sphereMeasure:Measure ℝ:=(volume.restrict (Ioc (-2:ℝ) 2)).withDensity (fun x↦ENNReal.ofReal (density x))
theorem density_nonneg(x:ℝ):0≤density x:=by unfold density;positivity
theorem density_measurable:Measurable density:=by unfold density;fun_prop
theorem sphere_integral(f:ℝ→ℝ):
    (∫x:ℝ,f x ∂sphereMeasure)=semicircle f:=by
  unfold sphereMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x↦ENNReal.ofReal (density x))
    (ENNReal.measurable_ofReal.comp density_measurable) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg _),smul_eq_mul]
  unfold density semicircle
  rw [intervalIntegral.integral_of_le (by norm_num: (-2:ℝ)≤2),←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by ring)
theorem sphere_mass:sphereMeasure univ=1:=by
  have H:(∫_:ℝ,(1:ℝ) ∂sphereMeasure)=1:=(sphere_integral _).trans semicircle_mass
  have I:Integrable (fun _:ℝ↦(1:ℝ)) sphereMeasure:=by
    by_contra h
    rw [integral_undef h] at H
    norm_num at H
  letI:IsFiniteMeasure sphereMeasure:=(integrable_const_iff_isFiniteMeasure one_ne_zero).mp I
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num)).mp
  simpa [integral_const,measureReal_def] using H

instance : IsProbabilityMeasure sphereMeasure:=⟨sphere_mass⟩
abbrev plane:=sphereMeasure.prod sphereMeasure
theorem sphere_support:∀ᵐx:ℝ ∂sphereMeasure, x∈Ioc (-2:ℝ) 2:=by
  unfold sphereMeasure
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioc
theorem plane_support:∀ᵐp:ℝ×ℝ ∂plane,p.1∈Ioc (-2:ℝ) 2 ∧ p.2∈Ioc (-2:ℝ) 2:=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).2 (sphere_support.mono (fun x hx↦sphere_support.mono (fun y hy↦⟨hx,hy⟩)))
theorem sphere_power_int(d:ℕ):Integrable (fun x:ℝ↦x^d) sphereMeasure:=by
  apply (integrable_const (2^d:ℝ)).mono' (by fun_prop)
  filter_upwards [sphere_support] with x hx
  change ‖x^d‖≤2^d
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨hx.1.le,hx.2⟩) _
def average(g:ℝ→ℝ):ℝ:=∫p:ℝ×ℝ,g (p.1-p.2) ∂plane
theorem gap_support:∀ᵐp:ℝ×ℝ ∂plane, |p.1-p.2|≤4:=by
  filter_upwards [plane_support] with p hp
  exact abs_le.2 ⟨by linarith [hp.1.1,hp.2.2],by linarith [hp.1.2,hp.2.1]⟩
theorem gap_power_int(d:ℕ):Integrable (fun p:ℝ×ℝ↦(p.1-p.2)^d) plane:=by
  apply (integrable_const (4^d:ℝ)).mono' (by fun_prop)
  filter_upwards [gap_support] with p hp
  change ‖(p.1-p.2)^d‖≤4^d
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hp _
theorem gap_mass:average (fun _↦1)=1:=by simp [average]
theorem gap_even_bound(d:ℕ):average (fun x↦x^(2*d))≤4^(2*d):=by
  unfold average
  have H:=integral_mono_ae (gap_power_int (2*d)) (integrable_const (4^(2*d):ℝ))
    (gap_support.mono (fun p hp↦by
      change (p.1-p.2)^(2*d)≤4^(2*d)
      have A:=pow_le_pow_left₀ (abs_nonneg (p.1-p.2)) hp (2*d)
      rw [←abs_pow,abs_of_nonneg (by rw [show 2*d=d*2 by omega,pow_mul];exact sq_nonneg _ : 0≤(p.1-p.2)^(2*d))] at A
      exact A))
  simpa using H
#print axioms sphere_mass
#print axioms sphere_integral
#print axioms gap_support
#print axioms gap_even_bound
end AdS5CFT4.Localization.PlanarGap
