import AdS5CFT4.Gauge.STULongParamUVSourceContinuity
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.UVLimit
open scoped Topology
theorem actual_param_response_continuous{c:Fin 6→ℂ}(M:ParamMode c):
    ∃src:ParamQ→UVSources,∃resp:ParamQ→UVResponses,Continuous src∧Continuous resp∧
      (∀q:ParamQ,Tendsto (fun t=>uvSourceRead (pModeUV M q t)) (𝓝[>] (0:ℝ)) (𝓝 (src q)))∧
      ∀q:ParamQ,Tendsto (uvFiniteResponse (pModeUV M q) (src q)) (𝓝[>] (0:ℝ)) (𝓝 (resp q)):=by
  classical
  obtain ⟨src,SC,SL,C,δ,C0,dp,d1,SB⟩:=actual_param_source_continuous_with_bound M
  let f(q:ParamQ):ℝ→UVResponses:=uvFiniteResponse (pModeUV M q) (src q)
  let D(q:ParamQ)(t:ℝ):UVResponses:=(t⁻¹:ℝ) • uvSourceTail (uvSourceRead (pModeUV M q t)-src q)
  have E(q:ParamQ)(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt (f q) (D q t) t:=by
    have H:t∈Ioo (0:ℝ) 1:=⟨ht.1,ht.2.trans_le d1⟩
    have R:1<1/t:=(lt_one_div (by norm_num) ht.1).mpr (by simpa using H.2)
    exact actual_uv_response_derivative (by norm_num:0<(1:ℝ)) ht.1 R (param_charge_pos q) (param_temp_pos q)
      (by norm_num:0<(2:ℂ).re) (by norm_num:(4:ℝ)≠0) (pModeUV M q) (src q) (actual_param_uv_state_ode M q H)
  have DB(q:ParamQ)(t:ℝ)(ht:t∈Ioo 0 δ):‖D q t‖≤C/sqrt t:=by
    unfold D
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    calc
      _ ≤ t⁻¹*‖uvSourceRead (pModeUV M q t)-src q‖:=mul_le_mul_of_nonneg_left (source_tail_norm _) (inv_pos.mpr ht.1).le
      _ ≤ t⁻¹*(C*sqrt t):=mul_le_mul_of_nonneg_left (SB q t ht) (inv_pos.mpr ht.1).le
      _ = _:=by field_simp [ht.1.ne',(sqrt_pos.mpr ht.1).ne'];rw [sq_sqrt ht.1.le];ring
  have U(q:ParamQ):∃resp:UVResponses,Tendsto (f q) (𝓝[>] (0:ℝ)) (𝓝 resp)∧
      ∀t∈Ioo 0 δ,‖f q t-resp‖≤2*C*sqrt t:=derivative_endpoint dp C0 (E q) (DB q)
  choose resp RL RB using U
  have FC(t:ℝ)(ht:t∈Ioo (0:ℝ) δ):Continuous (fun q=>f q t):=by
    change Continuous (fun q=>uvResponseC (pModeUV M q t)-(Real.log t) • uvTailC (src q))
    exact (uvResponseC.continuous.comp (actual_param_uv_state_cont M ⟨ht.1,ht.2.trans_le d1⟩)).sub
      ((show Continuous (fun _:ParamQ=>Real.log t) from continuous_const).smul (uvTailC.continuous.comp SC))
  refine ⟨src,resp,SC,?_,SL,RL⟩
  apply continuous_iff_continuousAt.mpr
  intro q0
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  have T:Tendsto (fun t:ℝ=>2*C*sqrt t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt (x:=(0:ℝ))
    simpa using (H.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto).const_mul (2*C)
  have I0:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 δ:=Ioo_mem_nhdsGT dp
  obtain ⟨t,ht,ht'⟩:=(I0.and (T.eventually_lt_const (by linarith:0<ε/3))).exists
  obtain ⟨ρ,rp,J0⟩:=Metric.continuousAt_iff.mp (FC t ht).continuousAt (ε/3) (by linarith)
  refine ⟨ρ,rp,?_⟩
  intro q hq
  have B0:dist (resp q) (f q t)<ε/3:=by
    rw [dist_comm,dist_eq_norm]
    exact (RB q t ht).trans_lt ht'
  have B1:dist (f q t) (f q0 t)<ε/3:=J0 hq
  have B2:dist (f q0 t) (resp q0)<ε/3:=by
    rw [dist_eq_norm]
    exact (RB q0 t ht).trans_lt ht'
  have H0:=dist_triangle (resp q) (f q t) (resp q0)
  have H1:=dist_triangle (f q t) (f q0 t) (resp q0)
  linarith
#print axioms actual_param_response_continuous
end AdS5CFT4.Gauge.STULongDual
