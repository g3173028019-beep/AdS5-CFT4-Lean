import AdS5CFT4.Gauge.KKNonlinearTAngularBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Actual differentiability of the angular warped mass integral.
Uniform compact-sphere lower and upper bounds control the
ordinary derivative under the integral. All variations are of
the literal scalar matrix T+tH. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Matrix Real Set MeasureTheory Filter
open scoped BigOperators Topology
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
    (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def angularVariation(Ts H:Mat)(t:ℝ)(ω:FiveSphere):ℝ:=(delta (Ts+t•H) (fluxPoint ω))⁻¹^3
def angularVariationPart(Ts H:Mat)(t:ℝ)(ω:FiveSphere):ℝ:=
    -3*delta H (fluxPoint ω)*(delta (Ts+t•H) (fluxPoint ω))⁻¹^4

theorem angularVariation_meas(Ts H:Mat)(t:ℝ):Measurable (angularVariation Ts H t):=by
  unfold angularVariation
  exact ((angular_delta_cont (Ts+t•H)).measurable.inv).pow_const 3
theorem angularVariationPart_meas(Ts H:Mat)(t:ℝ):Measurable (angularVariationPart Ts H t):=by
  unfold angularVariationPart
  exact (measurable_const.mul (angular_delta_cont H).measurable).mul
    (((angular_delta_cont (Ts+t•H)).measurable.inv).pow_const 4)

theorem actual_variation_point(Ts H:Mat)(t:ℝ)(ω:FiveSphere)
    (h:0<delta (Ts+t•H) (fluxPoint ω)):
    HasDerivAt (fun z=>angularVariation Ts H z ω) (angularVariationPart Ts H t ω) t:=by
  have J:HasDerivAt (fun z=>delta (Ts+z•H) (fluxPoint ω)) (delta H (fluxPoint ω)) t:=by
    simp_rw [actual_delta_add]
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (delta H (fluxPoint ω))).const_add (delta Ts (fluxPoint ω))
  unfold angularVariation angularVariationPart
  apply ((J.inv h.ne').pow 3).congr_deriv
  simp only [Pi.inv_apply]
  norm_num [one_div] <;> field_simp [h.ne'] <;> ring

theorem actual_variation_bound(Ts H:Mat){m M t:ℝ}(hm:0<m)(hM:0≤M)
    (ht:|t|<m/(2*(M+1)))(lo:∀ω:FiveSphere,m≤delta Ts (fluxPoint ω))
    (hi:∀ω:FiveSphere,|delta H (fluxPoint ω)|≤M)(ω:FiveSphere):
    ‖angularVariationPart Ts H t ω‖≤3*M*(m/2)⁻¹^4:=by
  have P:=actual_small_warp Ts H hm hM ht lo hi ω
  have D:0<delta (Ts+t•H) (fluxPoint ω):=by linarith
  have I:(delta (Ts+t•H) (fluxPoint ω))⁻¹≤(m/2)⁻¹:=
    (inv_le_inv₀ D (by positivity)).mpr P.le
  unfold angularVariationPart
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr D.le) _),abs_neg,
    abs_of_nonneg (by norm_num:0≤(3:ℝ))]
  calc _≤3*M*(delta (Ts+t•H) (fluxPoint ω))⁻¹^4:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi ω) (by norm_num))
          (pow_nonneg (inv_nonneg.mpr D.le) _)
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr D.le) I 4) (by positivity)

theorem actual_angular_integral_jet(Ts H:Mat)(hp:positiveScalar Ts):
    HasDerivAt (fun t:ℝ=>∫ω:FiveSphere,angularVariation Ts H t ω ∂sphereMeasure)
      (∫ω:FiveSphere,angularVariationPart Ts H 0 ω ∂sphereMeasure) 0:=by
  obtain ⟨m,M,hm,hM,lo,hi⟩:=actual_warp_bounds Ts H hp
  let s:Set ℝ:=Ioo (-m/(2*(M+1))) (m/(2*(M+1)))
  have e:0<m/(2*(M+1)):=by positivity
  have hs:s∈𝓝 (0:ℝ):=Ioo_mem_nhds (div_neg_of_neg_of_pos (neg_neg_of_pos hm) (by positivity)) e
  have small(t:ℝ)(ht:t∈s):|t|<m/(2*(M+1)):=by
    rw [abs_lt]
    constructor
    · have A:=ht.1
      change -m/(2*(M+1))<t at A
      rw [neg_div] at A
      exact A
    · exact ht.2
  have I0:Integrable (angularVariation Ts H 0) sphereMeasure:=by
    apply (integrable_const (m⁻¹^3)).mono' (angularVariation_meas Ts H 0).aestronglyMeasurable
    filter_upwards with ω
    have P:0<delta Ts (fluxPoint ω):=delta_pos Ts hp _ (actual_fluxPoint_unit ω)
    unfold angularVariation
    rw [zero_smul,add_zero,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr P.le) _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr P.le) ((inv_le_inv₀ P hm).mpr (lo ω)) _
  have B:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=sphereMeasure)
    (F:=angularVariation Ts H) (F':=angularVariationPart Ts H)
    (bound:=fun _=>3*M*(m/2)⁻¹^4) hs
    (Eventually.of_forall fun t=>(angularVariation_meas Ts H t).aestronglyMeasurable)
    I0 (angularVariationPart_meas Ts H 0).aestronglyMeasurable
    (Eventually.of_forall fun ω t ht=>actual_variation_bound Ts H hm hM (small t ht) lo hi ω)
    (integrable_const _)
    (Eventually.of_forall fun ω t ht=>actual_variation_point Ts H t ω
      (by linarith [actual_small_warp Ts H hm hM (small t ht) lo hi ω]))
  exact B.2
#print axioms actual_variation_point
#print axioms actual_angular_integral_jet
end AdS5CFT4.Gauge.KKNonAbelian
