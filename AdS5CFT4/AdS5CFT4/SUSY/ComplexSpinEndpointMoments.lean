import AdS5CFT4.SUSY.ComplexSpinEndpointMeasure
/-! The actual positive endpoint density has summable integrated harmonic
moments by the measured logarithmic mass, not merely a pointwise
Gauss convergence radius. This is the dominating series for a complex
exchanged-weight continuation all the way to the endpoint. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Set Filter MeasureTheory MarginalSpin PositiveLightcone CrossedDO
open scoped Topology Classical

def refPower(w:ℝ→ℝ)(n:ℕ)(r:ℝ):ℝ:=w r*(1-r)^n

def refCell(w:ℝ→ℝ)(n:ℕ)(r:ℝ):ℝ:=refPower w n r/((n:ℝ)+1)

def refMoment(c:ℝ)(w:ℝ→ℝ)(n:ℕ):ℝ:=∫r,refCell w n r ∂endpointMeasure c

lemma actual_reference_power_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ):
    Integrable (refPower w n) (endpointMeasure c):=by
  have M:Measurable (refPower w n):=by unfold refPower;have E:=Q.measurable;fun_prop
  apply Q.mass.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
  have R:0≤1-r:=by linarith [hr.2,Q.range.2]
  have E: (1-r)^n≤1:=pow_le_one₀ R (by linarith [hr.1])
  unfold refPower
  rw [Real.norm_of_nonneg (mul_nonneg P (pow_nonneg R _))]
  exact mul_le_of_le_one_right P E

lemma actual_reference_cell_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ):
    Integrable (refCell w n) (endpointMeasure c):=by
  unfold refCell
  simpa [div_eq_mul_inv,mul_comm] using (actual_reference_power_integrable Q n).const_mul (((n:ℝ)+1)⁻¹)

lemma actual_reference_cell_positive{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    ∀ᵐ r ∂endpointMeasure c,∀n,0≤refCell w n r:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P n
  unfold refCell refPower
  have R:0≤1-r:=by linarith [hr.2,Q.range.2]
  exact div_nonneg (mul_nonneg P (pow_nonneg R _)) (by positivity)

lemma actual_reference_cell_sum{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    ∀ᵐ r ∂endpointMeasure c,HasSum (fun n=>refCell w n r) (w r*(-Real.log r)/(1-r)):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
  have E:HasSum (fun n:ℕ=>w r*((1-r)^n/((n:ℝ)+1))) (w r*((-Real.log (1-(1-r)))/(1-r))):=
    (actual_harmonic_series Z).mul_left _
  rw [show 1-(1-r)=r by ring,←mul_div_assoc] at E
  apply E.congr
  intro n
  unfold refCell refPower
  ring

theorem actual_reference_moment_summable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    Summable (refMoment c w):=by
  have P:=actual_reference_cell_positive Q
  have S:=actual_reference_cell_sum Q
  apply summable_of_sum_le (c:=∫r,w r*(-Real.log r)/(1-r) ∂endpointMeasure c)
  · intro n
    exact integral_nonneg_of_ae (P.mono fun r hr=>hr n)
  · intro t
    unfold refMoment
    rw [←integral_finsetSum t (fun n _=>actual_reference_cell_integrable Q n)]
    apply integral_mono_ae (integrable_finsetSum t fun n _=>actual_reference_cell_integrable Q n) Q.logmass
    filter_upwards [P,S] with r hp hs
    rw [←hs.tsum_eq]
    exact hs.summable.sum_le_tsum t (fun n _=>hp n)

#print axioms actual_reference_moment_summable
end AdS5CFT4.SUSY.ComplexSpin
