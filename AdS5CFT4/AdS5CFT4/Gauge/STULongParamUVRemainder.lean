import AdS5CFT4.Gauge.STULongParamUVRows
import AdS5CFT4.Gauge.STULongParamGlobalModes
/-! A common analytic UV remainder with a single bound for the
entire compact parameter family. Physical global modes are
continuous in charge at each positive inverse radius. These
are the crucial uniformity inputs missing from pointwise UV
asymptotics alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
theorem actual_param_uv_remainder:
    ∃B:ℝ→C(ParamQ,End State15),∃K ρ:ℝ,0<K∧0<ρ∧∀q:ParamQ,∀t:ℝ,0<t→t<ρ→
      uvRankOperator (paramQ q) 1 2 4 t=uvRankOperator (paramQ q) 1 2 4 0+t • B t q∧‖B t q‖≤K:=by
  obtain ⟨A,AA,AE⟩:=actual_param_uv_analytic_family
  obtain ⟨B,BA,δ,dp,E⟩:=analytic_divided_difference AA
  obtain ⟨σ,sp,H⟩:=Metric.continuousAt_iff.mp BA.continuousAt (1:ℝ) (by norm_num)
  obtain ⟨ε,ep,Eq⟩:=Metric.mem_nhds_iff.mp AE
  have K:0<‖B 0‖+1:=by positivity
  let ρ:=min δ (min σ ε)
  refine ⟨B,‖B 0‖+1,ρ,K,lt_min dp (lt_min sp ep),?_⟩
  intro q t tp Ht
  have Tδ:‖t‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos tp];exact Ht.trans_le (min_le_left ..)
  have Tσ:dist t 0<σ:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos tp];exact Ht.trans_le ((min_le_right ..).trans (min_le_left ..))
  have Tε:t∈Metric.ball (0:ℝ) ε:=by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos tp];exact Ht.trans_le ((min_le_right ..).trans (min_le_right ..))
  have E0:=congrArg (fun f:C(ParamQ,End State15)=>f q) (E t Tδ)
  change A (0+t) q=A 0 q+t • B t q at E0
  rw [zero_add,Eq Tε q,AE.self_of_nhds q] at E0
  refine ⟨E0,?_⟩
  have B0:=H Tσ
  rw [dist_eq_norm] at B0
  have B1:=norm_add_le (B t-B 0) (B 0)
  rw [sub_add_cancel] at B1
  exact (ContinuousMap.norm_coe_le_norm (B t) q).trans (by linarith)
def pModeUV{c:Fin 6→ℂ}(M:ParamMode c)(q:ParamQ)(t:ℝ):State15:=uvPhysicalState (M.u q) t
theorem actual_param_uv_state_cont{c:Fin 6→ℂ}(M:ParamMode c){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    Continuous (fun q=>pModeUV M q t):=by
  have R:1<1/t:=(lt_one_div (by norm_num) ht.1).mpr (by simpa using ht.2)
  have H:=actual_param_global_cont M R
  apply continuous_pi
  intro i
  unfold pModeUV uvPhysicalState uvHatFromStatic
  exact continuous_const.mul ((continuous_pi_iff.mp H) i)
theorem actual_param_uv_state_ode{c:Fin 6→ℂ}(M:ParamMode c)(q:ParamQ){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (pModeUV M q) ((t⁻¹:ℝ) • uvRankOperator (paramQ q) 1 2 4 t (pModeUV M q t)) t:=by
  have H:=actual_global_uv_ode (by norm_num:0<(1:ℝ)) (param_charge_pos q) (param_temp_pos q)
      (by norm_num:0<(2:ℂ).re) (by norm_num:(4:ℝ)≠0) (M.u q) (M.evolution q) t ⟨ht.1,by simpa using ht.2⟩
  unfold pModeUV; exact H
#print axioms actual_param_uv_remainder
#print axioms actual_param_uv_state_ode
end AdS5CFT4.Gauge.STULongDual
