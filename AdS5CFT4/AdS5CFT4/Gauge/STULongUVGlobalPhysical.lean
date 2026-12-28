import AdS5CFT4.Gauge.STULongUVResponseLimit
import AdS5CFT4.Gauge.STULongUVPhysicalJet
/-! Apply the true UV source/finite-part theorem to any actual
original exterior solution, in particular to each independent
analytic ingoing horizon mode. No UV boundedness or AdS
asymptotic expansion is supplied as an assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem actual_global_uv_ode{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(u:ℝ→State15)
    (J:∀ r:ℝ, h < r →HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r):
    ∀t∈Ioo 0 (1/h),HasDerivAt (uvPhysicalState u)
      ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (uvPhysicalState u t)) t:=by
  intro t ht
  have H:h<1/t:=(lt_one_div hp ht.1).mpr ht.2
  have E:=actual_uv_weighted_deriv hp ht.1 H qp temp hs hk u (J (1/t) H)
  rw [actual_uv_operator_ext hp ht.1 H qp temp hs hk]
  exact E
theorem actual_global_uv_limits{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(u:ℝ→State15)
    (J:∀ r:ℝ, h < r →HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r):
    ∃src:UVSources,∃resp:UVResponses,
      Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 src)∧
      Tendsto (uvFiniteResponse (uvPhysicalState u) src) (𝓝[>] (0:ℝ)) (𝓝 resp)∧
      ∃C δ:ℝ,0≤C∧0<δ∧δ≤1/h∧∀t∈Ioo 0 δ,
        ‖uvSourceRead (uvPhysicalState u t)-src‖≤C*sqrt t∧
        ‖uvFiniteResponse (uvPhysicalState u) src t-resp‖≤2*C*sqrt t:=by
  exact actual_uv_finite_response_limits hp qp temp hs hk (one_div_pos.mpr hp) (uvPhysicalState u)
    (actual_global_uv_ode hp qp temp hs hk u J)
theorem actual_global_uv_growth{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(u:ℝ→State15)
    (J:∀ r:ℝ, h < r →HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r):
    ∃C δ:ℝ,0<C∧0<δ∧δ≤1/h∧∀ t:ℝ, 0 < t → t < δ →‖uvPhysicalState u t‖≤C/sqrt t:=by
  exact actual_uv_power_bound hp hs hk (one_div_pos.mpr hp) (uvPhysicalState u)
    (actual_global_uv_ode hp qp temp hs hk u J)
#print axioms actual_global_uv_limits
end AdS5CFT4.Gauge.STULongDual
