import AdS5CFT4.SUSY.CollinearCauchyFubini
import AdS5CFT4.SUSY.ComplexSpinEndpointMoments
/-! Actual positive Stieltjes power series away from the corner t=1.
Its coefficients are the genuine bounded moments of the endpoint
density multiplied by the strictly positive factor 1-r. This is the
second inverse transform, not a formal Taylor ansatz. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Set Filter MeasureTheory MarginalSpin PositiveLightcone CrossedDO ComplexSpin
open scoped Topology Classical

def powerMass(c:ℝ)(w:ℝ→ℝ)(n:ℕ):ℝ:=∫r,refPower w (n+1) r ∂endpointMeasure c
def stieltjesCell(w:ℝ→ℝ)(t:ℝ)(n:ℕ)(r:ℝ):ℝ:=t^n*refPower w (n+1) r

lemma actual_powerMass_nonneg{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ):
    0≤powerMass c w n:=by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
  have Z:0≤1-r:=by linarith [hr.2,Q.range.2]
  exact mul_nonneg P (pow_nonneg Z _)

lemma actual_powerMass_upper{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ):
    powerMass c w n≤∫r,w r ∂endpointMeasure c:=by
  apply integral_mono_ae (actual_reference_power_integrable Q (n+1)) Q.mass
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
  have Z:0≤1-r:=by linarith [hr.2,Q.range.2]
  exact mul_le_of_le_one_right P (pow_le_one₀ Z (by linarith [hr.1]))

lemma actual_stieltjesCell_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(t:ℝ)(n:ℕ):
    Integrable (stieltjesCell w t n) (endpointMeasure c):=
  (actual_reference_power_integrable Q (n+1)).const_mul _

theorem actual_stieltjesCell_series{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(t:ℝ)(T:t∈UnitOpen):
    HasSum (fun n:ℕ=>t^n*powerMass c w n) (stieltjes c w t):=by
  have G:Summable (fun n:ℕ=>t^n*(∫r,w r ∂endpointMeasure c)):=by
    have P:‖t‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos T.1] using T.2
    exact (summable_geometric_of_norm_lt_one P).mul_right _
  have B(n:ℕ):(∫r,‖stieltjesCell w t n r‖ ∂endpointMeasure c)≤t^n*(∫r,w r ∂endpointMeasure c):=by
    have E:∀ᵐ r ∂endpointMeasure c,‖stieltjesCell w t n r‖=stieltjesCell w t n r:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
      have Z:0≤1-r:=by linarith [hr.2,Q.range.2]
      exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg T.1.le _) (mul_nonneg P (pow_nonneg Z _)))
    rw [integral_congr_ae E]
    unfold stieltjesCell
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (actual_powerMass_upper Q n) (pow_nonneg T.1.le _)
  have J:Summable (fun n:ℕ=>∫r,‖stieltjesCell w t n r‖ ∂endpointMeasure c):=
    G.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) B
  have H:=hasSum_integral_of_summable_integral_norm (actual_stieltjesCell_integrable Q t) J
  have E:∀ᵐ r ∂endpointMeasure c,∑'n,stieltjesCell w t n r=jointKernel w r t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
    have P:‖(1-r)*t‖<1:=by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg Z.1.le T.1.le)]
      exact (mul_le_of_le_one_right Z.1.le T.2.le).trans_lt Z.2
    have L:HasSum (fun n=>stieltjesCell w t n r) (jointKernel w r t):=by
      convert (hasSum_geometric_of_norm_lt_one P).mul_left (w r*(1-r)) using 1
      · funext n;unfold stieltjesCell refPower;rw [mul_pow,pow_succ];ring
      · unfold jointKernel cauchyKernel;ring
    exact L.tsum_eq
  rw [integral_congr_ae E] at H
  unfold stieltjesCell at H
  simp_rw [integral_const_mul] at H
  exact H

#print axioms actual_stieltjesCell_series
end AdS5CFT4.SUSY.CollinearCauchy
