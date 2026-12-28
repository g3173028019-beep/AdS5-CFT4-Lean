import AdS5CFT4.Gauge.STULongParamUVUniformGrowth
/-! The measured physical UV source limit is continuous in
the genuine distinct-charge family, not just each finite
cutoff value. Common O(√t) endpoint error justifies the
parameter continuation from the true neutral nonzero Evans
value. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.UVLimit
open scoped Topology
theorem param_source_read_cont{c:Fin 6→ℂ}(M:ParamMode c){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    Continuous (fun q=>uvSourceRead (pModeUV M q t)):=
  uvSourceC.continuous.comp (actual_param_uv_state_cont M ht)
theorem actual_param_source_continuous_with_bound{c:Fin 6→ℂ}(M:ParamMode c):
    ∃src:ParamQ→UVSources,Continuous src∧
      (∀q:ParamQ,Tendsto (fun t=>uvSourceRead (pModeUV M q t)) (𝓝[>] (0:ℝ)) (𝓝 (src q))) ∧
      ∃C δ:ℝ,0≤C∧0<δ∧δ≤1∧∀q:ParamQ,∀t∈Ioo 0 δ,‖uvSourceRead (pModeUV M q t)-src q‖≤C*sqrt t:=by
  classical
  obtain ⟨B,K,C,δ,Kp,Cp,dp,d1,AB⟩:=actual_param_uv_uniform_bound M
  let L:=uvSourceC.restrictScalars ℝ
  let f(q:ParamQ)(t:ℝ):UVSources:=uvSourceRead (pModeUV M q t)
  let df(q:ParamQ)(t:ℝ):UVSources:=L (B t q (pModeUV M q t))
  have D (q:ParamQ)(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt (f q) (df q t) t:=by
    have H:t∈Ioo (0:ℝ) 1:=⟨ht.1,ht.2.trans_le d1⟩
    have E:=L.hasFDerivAt.comp_hasDerivAt t (actual_param_uv_state_ode M q H)
    apply E.congr_deriv
    rw [map_smul,(AB q t ht).1]
    change t⁻¹ • L (uvRankOperator (paramQ q) 1 2 4 0 (pModeUV M q t)+t • B t q (pModeUV M q t))=_
    rw [map_add,map_smul]
    have Z:L (uvRankOperator (paramQ q) 1 2 4 0 (pModeUV M q t))=0:=by
      change uvSourceC (uvRankOperator (paramQ q) 1 2 4 0 (pModeUV M q t))=0
      simpa using uv_source_operator_zero (paramQ q) 1 (by norm_num:0<(2:ℂ).re) (by norm_num:(4:ℝ)≠0) (pModeUV M q t)
    rw [Z,zero_add,smul_smul,inv_mul_cancel₀ ht.1.ne',one_smul]
  let G:=‖L‖*K*C
  have G0:0≤G:=by unfold G;positivity
  have H (q:ParamQ)(t:ℝ)(ht:t∈Ioo 0 δ):‖df q t‖≤G/sqrt t:=by
    calc
      _ ≤ ‖L‖*‖B t q (pModeUV M q t)‖:=L.le_opNorm _
      _ ≤ ‖L‖*(‖B t q‖*‖pModeUV M q t‖):=mul_le_mul_of_nonneg_left ((B t q).le_opNorm _) (norm_nonneg L)
      _ ≤ ‖L‖*(K*(C/sqrt t)):=mul_le_mul_of_nonneg_left
        (mul_le_mul (AB q t ht).2.1 (AB q t ht).2.2 (norm_nonneg _) Kp.le) (norm_nonneg L)
      _ = _:=by unfold G;ring
  have U (q:ParamQ):∃src:UVSources,Tendsto (f q) (𝓝[>] (0:ℝ)) (𝓝 src)∧
      ∀t∈Ioo 0 δ,‖f q t-src‖≤2*G*sqrt t:=derivative_endpoint dp G0 (D q) (H q)
  choose src S SB using U
  refine ⟨src,?_,S,2*G,δ,by positivity,dp,d1,SB⟩
  apply continuous_iff_continuousAt.mpr
  intro q0
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  have T:Tendsto (fun t:ℝ=>2*G*sqrt t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt (x:=(0:ℝ))
    simpa using (H.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto).const_mul (2*G)
  have I0:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 δ:=Ioo_mem_nhdsGT dp
  obtain ⟨t,ht,ht'⟩:=(I0.and (T.eventually_lt_const (by linarith:0<ε/3))).exists
  have J:ContinuousAt (fun q=>f q t) q0:=(param_source_read_cont M ⟨ht.1,ht.2.trans_le d1⟩).continuousAt
  obtain ⟨ρ,rp,J0⟩:=Metric.continuousAt_iff.mp J (ε/3) (by linarith)
  refine ⟨ρ,rp,?_⟩
  intro q hq
  have B0:dist (src q) (f q t)<ε/3:=by
    rw [dist_comm,dist_eq_norm]
    exact (SB q t ht).trans_lt ht'
  have B1:dist (f q t) (f q0 t)<ε/3:=J0 hq
  have B2:dist (f q0 t) (src q0)<ε/3:=by
    rw [dist_eq_norm]
    exact (SB q0 t ht).trans_lt ht'
  have H0:=dist_triangle (src q) (f q t) (src q0)
  have H1:=dist_triangle (f q t) (f q0 t) (src q0)
  linarith
theorem actual_param_source_continuous{c:Fin 6→ℂ}(M:ParamMode c):
    ∃src:ParamQ→UVSources,Continuous src∧
      ∀q:ParamQ,Tendsto (fun t=>uvSourceRead (pModeUV M q t)) (𝓝[>] (0:ℝ)) (𝓝 (src q)):=by
  obtain ⟨src,C,S,_⟩:=actual_param_source_continuous_with_bound M
  exact ⟨src,C,S⟩
#print axioms actual_param_source_continuous_with_bound
#print axioms actual_param_source_continuous
end AdS5CFT4.Gauge.STULongDual
