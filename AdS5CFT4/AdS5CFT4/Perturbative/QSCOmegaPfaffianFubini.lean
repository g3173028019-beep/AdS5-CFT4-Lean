import AdS5CFT4.Perturbative.QSCOmegaPfaffianDouble

/-! Fubini of the actual divided polarization, not of two individually
divergent bare in-cut poles. Nil-Pf cut density removes the diagonal;
the divided polarization is an explicit integrability hypothesis here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

theorem ae_cut_pair(a b:ℝ):
    ∀ᵐp:ℝ×ℝ ∂(cutMeasure a b).prod (cutMeasure a b),p∈Icc a b ×ˢ Icc a b:=by
  change ∀ᵐp:ℝ×ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)),
    p∈Icc a b ×ˢ Icc a b
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem omega_first_integrable(a b:ℝ)(F:ℝ→Mat4)(z:ℂ)
    (Z:∀x∈Icc a b,z≠(x:ℂ))
    (Q:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b))):
    Integrable (omegaFirst F z) ((cutMeasure a b).prod (cutMeasure a b)):=by
  let μ:Measure (ℝ×ℝ):=(cutMeasure a b).prod (cutMeasure a b)
  let h:ℝ→ℂ:=fun x=>(z-(x:ℂ))⁻¹
  have L:ContinuousOn h (Icc a b):=
    (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀
      (fun x X=>sub_ne_zero.mpr (Z x X))
  obtain ⟨M,B⟩:=isCompact_Icc.exists_bound_of_continuousOn L
  have C:Measurable (fun p:ℝ×ℝ=>h p.1):=by
    unfold h
    exact (measurable_const.sub (Complex.continuous_ofReal.measurable.comp measurable_fst)).inv
  have D:∀ᵐp:ℝ×ℝ ∂μ,‖h p.1‖≤M:=by
    filter_upwards [ae_cut_pair a b] with p P
    exact B _ P.1
  exact Q.mul_bdd C.aestronglyMeasurable D

theorem omega_second_integrable(a b:ℝ)(F:ℝ→Mat4)(z:ℂ)
    (A:Integrable (omegaFirst F z) ((cutMeasure a b).prod (cutMeasure a b))):
    Integrable (omegaSecond F z) ((cutMeasure a b).prod (cutMeasure a b)):=by
  apply A.swap.neg.congr
  filter_upwards with p
  exact (omega_second_swap F z p).symm

theorem omega_integral_second(a b:ℝ)(F:ℝ→Mat4)(z:ℂ):
    (∫p,omegaSecond F z p ∂(cutMeasure a b).prod (cutMeasure a b))=
      -(∫p,omegaFirst F z p ∂(cutMeasure a b).prod (cutMeasure a b)):=by
  simp_rw [omega_second_swap]
  rw [integral_neg,integral_prod_swap]

theorem omega_pf_actual_quotient(a b:ℝ)(F:ℝ→Mat4)(z:ℂ)
    (H:ContinuousOn F (Icc a b))(Z:∀x∈Icc a b,z≠(x:ℂ))
    (P:∀x∈Icc a b,omegaPf (F x)=0)
    (Q:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b))):
    omegaPf (omegaCauchy a b F z)=
      ∫p,omegaFirst F z p ∂(cutMeasure a b).prod (cutMeasure a b):=by
  have A:=omega_first_integrable a b F z Z Q
  have B:=omega_second_integrable a b F z A
  have E:(∫p,omegaDouble F z p ∂(cutMeasure a b).prod (cutMeasure a b))=
    ∫p,omegaFirst F z p-omegaSecond F z p ∂(cutMeasure a b).prod (cutMeasure a b):=by
    apply integral_congr_ae
    filter_upwards [ae_cut_pair a b] with ⟨x,y⟩ K
    exact omega_partial_fraction F z x y (Z x K.1) (Z y K.2) (P x K.1)
  rw [integral_sub A B,omega_integral_second,omega_double_actual a b F H z Z] at E
  linear_combination E/2

def omegaDivMoment(a b:ℝ)(F:ℝ→Mat4)(x:ℝ):ℂ:=
  ∫y,omegaDivPol F (x,y) ∂cutMeasure a b

theorem omega_pf_actual_inner(a b:ℝ)(F:ℝ→Mat4)(z:ℂ)
    (H:ContinuousOn F (Icc a b))(Z:∀x∈Icc a b,z≠(x:ℂ))
    (P:∀x∈Icc a b,omegaPf (F x)=0)
    (Q:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b))):
    omegaPf (omegaCauchy a b F z)=
      ∫x,omegaDivMoment a b F x/(z-(x:ℂ)) ∂cutMeasure a b:=by
  rw [omega_pf_actual_quotient a b F z H Z P Q,
      integral_prod _ (omega_first_integrable a b F z Z Q)]
  unfold omegaFirst omegaDivMoment
  simp_rw [div_eq_mul_inv,integral_mul_const]

#print axioms omega_pf_actual_inner
end AdS5CFT4.Perturbative.QSC.MixedQ
