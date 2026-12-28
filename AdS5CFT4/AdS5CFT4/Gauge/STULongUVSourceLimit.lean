import AdS5CFT4.Gauge.STULongUVGrowth
import AdS5CFT4.Gauge.STULongUVSourceRead
import AdS5CFT4.Gauge.UVIntegrableDerivative
/-! Actual finite UV source limits for every genuine solution
of the full weighted physical Fuchs operator. All eight
leading source reads annihilate the exact UV residue. Their
derivatives therefore carry only the actual bounded analytic
remainder times the controlled O(t^-1/2) state; no convergence
of a formal asymptotic series is an assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
open AdS5CFT4.Gauge.UVLimit
theorem actual_uv_source_limits{Q:Charge}{h:ℝ}(hp:0<h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {δ0:ℝ}(dp:0<δ0)(y:ℝ→State15)
    (J:∀t∈Ioo 0 δ0,HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (y t)) t):
    ∃L:UVSources,Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 L)∧
      ∃C δ:ℝ,0≤C∧0<δ∧δ≤δ0∧∀t∈Ioo 0 δ,‖uvSourceRead (y t)-L‖≤C*sqrt t:=by
  obtain ⟨C,η,Cp,ηp,η0,Y⟩:=actual_uv_power_bound hp hs hk dp y J
  obtain ⟨B,K,ρ,Kp,ρp,AB⟩:=actual_uv_remainder Q h hs hk
  let δ:=min η ρ
  have dp':0<δ:=lt_min ηp ρp
  let L:=uvSourceC.restrictScalars ℝ
  let f:=fun t=>L (y t)
  let df:=fun t=>L (B t (y t))
  have D:∀t∈Ioo 0 δ,HasDerivAt f (df t) t:=by
    intro t ht
    have H:t∈Ioo 0 δ0:=⟨ht.1,ht.2.trans_le ((min_le_left ..).trans η0)⟩
    have E:=L.hasFDerivAt.comp_hasDerivAt t (J t H)
    apply E.congr_deriv
    rw [map_smul,(AB t ht.1 (ht.2.trans_le (min_le_right ..))).1]
    change t⁻¹ • L (uvRankOperator Q h s (k:ℂ) 0 (y t)+t • B t (y t))=_
    rw [map_add,map_smul]
    have Z:L (uvRankOperator Q h s (k:ℂ) 0 (y t))=0:=uv_source_operator_zero Q h hs hk (y t)
    rw [Z,zero_add,smul_smul,inv_mul_cancel₀ ht.1.ne',one_smul]
  let M:=‖L‖*K*C
  have M0:0≤M:=by unfold M;positivity
  have H:∀t∈Ioo 0 δ,‖df t‖≤M/sqrt t:=by
    intro t ht
    calc
      _ ≤ ‖L‖*‖B t (y t)‖:=L.le_opNorm _
      _ ≤ ‖L‖*(‖B t‖*‖y t‖):=mul_le_mul_of_nonneg_left ((B t).le_opNorm _) (norm_nonneg L)
      _ ≤ ‖L‖*(K*(C/sqrt t)):=mul_le_mul_of_nonneg_left
        (mul_le_mul (AB t ht.1 (ht.2.trans_le (min_le_right ..))).2
          (Y t ht.1 (ht.2.trans_le (min_le_left ..))) (norm_nonneg _) Kp.le) (norm_nonneg L)
      _ = _:=by unfold M;ring
  obtain ⟨src,S,SB⟩:=derivative_endpoint dp' M0 D H
  exact ⟨src,S,2*M,δ,by positivity,dp',(min_le_left ..).trans η0,SB⟩
#print axioms actual_uv_source_limits
end AdS5CFT4.Gauge.STULongDual
