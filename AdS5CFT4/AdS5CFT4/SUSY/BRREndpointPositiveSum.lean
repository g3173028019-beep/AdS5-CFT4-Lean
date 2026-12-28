import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! A precise positive-summation lemma for the endpoint inversion
application: finite total L¹ mass plus pointwise actual summability
makes the real tsum integrable. It is not enough merely to assign
an integral to the tsum of a possibly divergent series. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open MeasureTheory Filter
open scoped ENNReal

theorem actual_integrable_positive_tsum{ι:Type*}[Countable ι](μ:Measure ℝ)
    (f:ι→ℝ→ℝ)(M:∀i,Measurable (f i))(I:∀i,Integrable (f i) μ)
    (P:∀ᵐ x ∂μ,∀i,0≤f i x)(S:∀ᵐ x ∂μ,Summable (fun i=>f i x))
    (J:Summable (fun i=>∫x,‖f i x‖ ∂μ)):
    Integrable (fun x=>∑'i,f i x) μ:=by
  have Q:∀ᵐ x ∂μ,0≤∑'i,f i x:=P.mono fun x hx=>tsum_nonneg hx
  refine ⟨(Measurable.tsum M).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal Q]
  have E:(∫⁻x,ENNReal.ofReal (∑'i,f i x) ∂μ)=∫⁻x,∑'i,ENNReal.ofReal (f i x) ∂μ:=by
    apply lintegral_congr_ae
    filter_upwards [P,S] with x hP hS
    exact ENNReal.ofReal_tsum_of_nonneg hP hS
  have U:∀i,AEMeasurable (fun x=>ENNReal.ofReal (f i x)) μ:=fun i=>(ENNReal.measurable_ofReal.comp (M i)).aemeasurable
  rw [E,lintegral_tsum U]
  have F(i:ι):(∫⁻x,ENNReal.ofReal (f i x) ∂μ)=ENNReal.ofReal (∫x,‖f i x‖ ∂μ):=by
    have H:∀ᵐ x ∂μ,0≤f i x:=P.mono fun x hx=>hx i
    rw [←ofReal_integral_eq_lintegral_ofReal (I i) H]
    congr 1
    apply integral_congr_ae
    filter_upwards [H] with x hx
    exact (Real.norm_of_nonneg hx).symm
  simp_rw [F]
  exact J.tsum_ofReal_lt_top

#print axioms actual_integrable_positive_tsum
end AdS5CFT4.SUSY.CrossedDO
