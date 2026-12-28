import AdS5CFT4.SUSY.BRRLightconeBoundaryWeight
/-! Exact leading normalization of the actual protected-subtracted BRR
edge, L(x)/x⁴→1/6, obtained by repeated literal derivative-ratio limits.
This will normalize the near-twist-four aggregate OPE edge, beyond
merely locating the accumulation point. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Set Filter PositiveLightcone
open scoped Topology

lemma actual_edge_ratio_lift(f f':ℝ→ℝ)(n:ℕ)(D:∀x<1,HasDerivAt f (f' x) x)(Z:f 0=0)
    (l:ℝ)(L:Tendsto (fun x:ℝ=>f' x/x^n) (𝓝[>] (0:ℝ)) (𝓝 l)):
    Tendsto (fun x:ℝ=>f x/x^(n+1)) (𝓝[>] (0:ℝ)) (𝓝 (l/((n:ℝ)+1))):=by
  have A:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(D 0 (by norm_num)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    simpa only [Z] using E
  have B:Tendsto (fun x:ℝ=>x^(n+1)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:ContinuousAt (fun x:ℝ=>x^(n+1)) 0:=continuousAt_id.pow _
    simpa only [zero_pow (Nat.succ_ne_zero n)] using E.tendsto.mono_left nhdsWithin_le_nhds
  have E:Tendsto (fun x:ℝ=>f' x/(((n:ℝ)+1)*x^n)) (𝓝[>] (0:ℝ)) (𝓝 (l/((n:ℝ)+1))):=by
    apply (L.div_const ((n:ℝ)+1)).congr'
    filter_upwards with x
    rw [div_div,mul_comm]
  exact HasDerivAt.lhopital_zero_right_on_Ioo (show (0:ℝ)<1 by norm_num)
    (fun x hx=>D x hx.2)
    (fun x _=>by simpa using hasDerivAt_pow (n+1) x)
    (fun x hx=>by have P:0<x:=hx.1;positivity) A B E

lemma actual_edgeJet3_ratio:Tendsto (fun x:ℝ=>edgeJet3 x/x^1) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  have C:ContinuousAt (fun x:ℝ=>4/(1-x)^2) 0:=by fun_prop (disch:=norm_num)
  have L:Tendsto (fun x:ℝ=>4/(1-x)^2) (𝓝[>] (0:ℝ)) (𝓝 4):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  unfold edgeJet3
  rw [pow_one]
  field_simp [hx.1.ne',show (1:ℝ)-x≠0 by linarith [hx.2]]

theorem actual_edgeNumerator_lead:Tendsto (fun x:ℝ=>edgeNumerator x/x^4)
    (𝓝[>] (0:ℝ)) (𝓝 (1/6)):=by
  have A:=actual_edge_ratio_lift edgeJet2 edgeJet3 1 actual_edgeJet2 (by norm_num [edgeJet2]) 4 actual_edgeJet3_ratio
  norm_num at A
  have B:=actual_edge_ratio_lift edgeJet1 edgeJet2 2 actual_edgeJet1 (by norm_num [edgeJet1]) 2 A
  norm_num at B
  have C:=actual_edge_ratio_lift edgeNumerator edgeJet1 3 actual_edgeJet0 (by norm_num [edgeNumerator]) (2/3) B
  norm_num at C
  convert C using 1 <;>norm_num

theorem actual_long_boundary_lead:Tendsto (fun x:ℝ=>longBoundary x/x^4) (𝓝[>] (0:ℝ)) (𝓝 (1/6)):=by
  have A:ContinuousAt (fun x:ℝ=>(1-x)^2) 0:=by fun_prop
  have B:Tendsto (fun x:ℝ=>(1-x)^2) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using A.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have E:=actual_edgeNumerator_lead.div B one_ne_zero
  rw [div_one] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  rw [actual_edgeNumerator x hx]
  change edgeNumerator x/x^4/(1-x)^2=edgeNumerator x/(1-x)^2/x^4
  ring

#print axioms actual_edgeNumerator_lead
#print axioms actual_long_boundary_lead
end AdS5CFT4.SUSY.PositiveCrossing
