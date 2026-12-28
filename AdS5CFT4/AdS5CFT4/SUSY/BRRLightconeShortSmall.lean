import AdS5CFT4.SUSY.BRRLightconeShortAlgebra
import AdS5CFT4.SUSY.LightconeCrossingLimit
import Mathlib.Analysis.Calculus.LHopital
/-! Actual BRR small crossed-coordinate source limit. All apparent
negative powers were removed by the exact prior rational identity.
The only logarithmic jet is verified by real L'Hôpital and the
original derivative log(1-y)'=−1/(1-y), not a formal cancellation. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Set Filter PositiveLightcone
open scoped Topology

lemma actual_short_log_remainder:Tendsto shortLogRemainder (𝓝[>] (0:ℝ)) (𝓝 (-1/2)):=by
  unfold shortLogRemainder
  have C:ContinuousAt (fun y:ℝ=>log (1-y)+y) 0:=by
    have N:(1:ℝ)-0≠0:=by norm_num
    exact ((continuousAt_const.sub continuousAt_id).log N).add continuousAt_id
  have A:Tendsto (fun y:ℝ=>log (1-y)+y) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have B:Tendsto (fun y:ℝ=>y^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have T:ContinuousAt (fun y:ℝ=>y^2) 0:=continuousAt_id.pow _
    simpa using T.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have E:Tendsto (fun y:ℝ=>(-y/(1-y))/(2*y)) (𝓝[>] (0:ℝ)) (𝓝 (-1/2)):=by
    have C:ContinuousAt (fun y:ℝ=>-1/(2*(1-y))) 0:=by fun_prop (disch:=norm_num)
    have F:Tendsto (fun y:ℝ=>-1/(2*(1-y))) (𝓝[>] (0:ℝ)) (𝓝 (-1/2)):=by
      simpa using C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    apply F.congr'
    have V:∀ᶠ y in 𝓝[>] (0:ℝ),y∈UnitOpen:=Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [V] with y hy
    field_simp [hy.1.ne',show (1:ℝ)-y≠0 by linarith [hy.2]]
  exact HasDerivAt.lhopital_zero_right_on_Ioo (show (0:ℝ)<1 by norm_num)
    (fun y hy=>by
      have F:HasDerivAt (fun x=>log (1-x)+x) (-(1-y)⁻¹+1) y:=
        (actual_log_jet hy.2).add (hasDerivAt_id y)
      convert F using 1
      field_simp [show (1:ℝ)-y≠0 by linarith [hy.2]] <;> ring)
    (fun y _=>by simpa using hasDerivAt_pow 2 y)
    (fun y hy=>by have Z:0<y:=hy.1;positivity) A B E

lemma smallA_cont(q x:ℝ)(X:x∈UnitOpen):ContinuousAt (smallA q x) 0:=by
  have N:x≠0:=X.1.ne'
  have U:1-x≠0:=by linarith [X.2]
  unfold smallA
  fun_prop (disch:=first | assumption | positivity | norm_num)

lemma smallB_cont(q x:ℝ)(X:x∈UnitOpen):ContinuousAt (smallB q x) 0:=by
  have N:x≠0:=X.1.ne'
  unfold smallB
  fun_prop (disch:=first | assumption | positivity | norm_num)

lemma smallC_cont(q x:ℝ)(X:x∈UnitOpen):ContinuousAt (smallC q x) 0:=by
  have N:x≠0:=X.1.ne'
  have U:1-x≠0:=by linarith [X.2]
  unfold smallC
  fun_prop (disch:=first | assumption | positivity | norm_num)

theorem actual_short_small_limit(q x:ℝ)(X:x∈UnitOpen):
    Tendsto (shortOff q x) (𝓝[>] (0:ℝ)) (𝓝 (1+1/(1-x)^2+q/(1-x))) :=by
  have A: Tendsto (smallA q x) (𝓝[>] (0:ℝ)) (𝓝 (smallA q x 0)):=(smallA_cont q x X).tendsto.mono_left nhdsWithin_le_nhds
  have B: Tendsto (smallB q x) (𝓝[>] (0:ℝ)) (𝓝 (smallB q x 0)):=(smallB_cont q x X).tendsto.mono_left nhdsWithin_le_nhds
  have C: Tendsto (smallC q x) (𝓝[>] (0:ℝ)) (𝓝 (smallC q x 0)):=(smallC_cont q x X).tendsto.mono_left nhdsWithin_le_nhds
  have L:= (A.add (B.mul_const (log (1-x)))).add ((C.add_const (smallD q x*log (1-x))).mul actual_short_log_remainder)
  rw [actual_small_edge_value q x X.1.ne' (by linarith [X.2])] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT X.1] with y hy
  have Y:y∈UnitOpen:=⟨hy.1,hy.2.trans X.2⟩
  exact (actual_small_edge_source q x y X.1.ne' Y.1.ne' (by linarith [X.2]) (by linarith [Y.2]) (by linarith [hy.2])).symm

#print axioms actual_short_log_remainder
#print axioms actual_short_small_limit
end AdS5CFT4.SUSY.PositiveCrossing
