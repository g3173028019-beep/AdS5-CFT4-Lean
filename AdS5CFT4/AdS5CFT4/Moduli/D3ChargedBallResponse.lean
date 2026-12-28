import AdS5CFT4.Moduli.D3ChargedBallInfimum
/-! Isolate the actual physical same-mass charge response by taking
small physical balls in the *same charged geometry*; μR⁴,νR⁶
both approach zero. The common quadratic error is o(R⁶).
The positive dimensionless cutoff is kept fixed in this limit and
removed afterwards. This order is explicit; no full UV or global
HRT limit is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open HeatBall MeasureTheory Set Filter
open scoped Interval Topology

theorem small_ball_charge {b ε δ M:ℝ}(hb:0≤b)(hε:0<ε)(hδ:0<δ)(hδε:δ≤ε)(hRM:S b ε≤M)
    {μ ν:ℝ}(m:0≤μ)(n:0≤ν):
    Tendsto (fun R:ℝ=>
      (infArea (μ*R^4) (ν*R^6) b ε δ M-infArea (μ*R^4) 0 b ε δ M)/R^6)
      (𝓝[>] 0) (𝓝 (ν*P2 b ε)):=by
  obtain ⟨C,Cp,h⟩:=absolute_inf_error hb hε hδ hδε hRM
  let g:ℝ→ℝ:=fun R=>C*R^2*((μ+ν*R^2)^2+μ^2)
  have cg:ContinuousAt g 0:=by unfold g;fun_prop
  have hg:Tendsto g (𝓝[>] 0) (𝓝 0):=by
    simpa [g] using (cg.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  have smallA:Tendsto (fun R:ℝ=>μ*R^4+ν*R^6) (𝓝[>] 0) (𝓝 0):=by
    have e:ContinuousAt (fun R:ℝ=>μ*R^4+ν*R^6) 0:=by fun_prop
    simpa using (e.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  have smallB:Tendsto (fun R:ℝ=>μ*R^4*M^4) (𝓝[>] 0) (𝓝 0):=by
    have e:ContinuousAt (fun R:ℝ=>μ*R^4*M^4) 0:=by fun_prop
    simpa using (e.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  have ev:∀ᶠ R in 𝓝[>] (0:ℝ),|((infArea (μ*R^4) (ν*R^6) b ε δ M-infArea (μ*R^4) 0 b ε δ M)/R^6)-
      ν*P2 b ε|≤g R:=by
    filter_upwards [self_mem_nhdsWithin,smallA (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      smallB (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with R Rp ha hs
    change 0<R at Rp
    change μ*R^4+ν*R^6<1 at ha
    change μ*R^4*M^4<1/2 at hs
    have hp:0≤μ*R^4:=by positivity
    have hq:0≤ν*R^6:=by positivity
    have r1:=h (μ*R^4) (ν*R^6) hp hq ha.le hs.le
    have r0:=h (μ*R^4) 0 hp le_rfl (by linarith) hs.le
    let u:=infArea (μ*R^4) (ν*R^6) b ε δ M-linArea b ε (μ*R^4) (ν*R^6)
    let v:=infArea (μ*R^4) 0 b ε δ M-linArea b ε (μ*R^4) 0
    have er:|u-v|≤C*((μ*R^4+ν*R^6)^2+(μ*R^4)^2):=by
      calc
        _≤|u|+|v|:=by simpa [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
        _≤_:=by unfold u v; nlinarith only [r1,r0]
    have E:((infArea (μ*R^4) (ν*R^6) b ε δ M-infArea (μ*R^4) 0 b ε δ M)/R^6)-
        ν*P2 b ε=(u-v)/R^6:=by
      unfold u v linArea
      field_simp [Rp.ne']
      ring
    rw [E,abs_div,abs_of_pos (pow_pos Rp 6)]
    apply (div_le_iff₀ (pow_pos Rp 6)).mpr
    refine er.trans_eq ?_
    unfold g
    ring
  have lo:Tendsto (fun R=>ν*P2 b ε-g R) (𝓝[>]0) (𝓝 (ν*P2 b ε)):=by
    simpa using (tendsto_const_nhds (x:=ν*P2 b ε)).sub hg
  have up:Tendsto (fun R=>ν*P2 b ε+g R) (𝓝[>]0) (𝓝 (ν*P2 b ε)):=by
    simpa using (tendsto_const_nhds (x:=ν*P2 b ε)).add hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [ev] with R e
    linarith [(abs_le.mp e).1]
  · filter_upwards [ev] with R e
    linarith [(abs_le.mp e).2]

def physicalS(L G m a R ε:ℝ):ℝ:=
    (Real.pi*L^3/G)*infArea (massP L m*R^4) (chargeP L a*R^6) (edge 1 ε) ε (ε/2) 2

theorem regulated_charge_slope {L:ℝ}(lp:0<L)(G m a:ℝ)(mp:0≤m)
    {ε:ℝ}(ep:0<ε)(e1:ε<1):
    Tendsto (fun R:ℝ=>(physicalS L G m a R ε-physicalS L G m 0 R ε)/R^6)
      (𝓝[>]0) (𝓝 ((Real.pi*L^3/G)*chargeP L a*P2 (edge 1 ε) ε)):=by
  have h:=small_ball_charge (b:=edge 1 ε) (δ:=ε/2) (M:=2)
    (Real.sqrt_nonneg _) ep (by positivity:0<ε/2) (by linarith:ε/2≤ε)
    (by rw [edge_S (by norm_num) ep e1];norm_num)
    (show 0≤massP L m by unfold massP;positivity)
    (show 0≤chargeP L a by unfold chargeP;positivity)
  have e:chargeP L 0=0:=by unfold chargeP;simp
  convert (tendsto_const_nhds (x:=Real.pi*L^3/G)).mul h using 2
  · unfold physicalS
    rw [e,zero_mul]
    ring
  · ring

theorem charge_primitive_UV:
    Tendsto (fun ε:ℝ=>P2 (edge 1 ε) ε) (𝓝[>]0) (𝓝 (-1/35)):=by
  have eq:(fun ε:ℝ=>P2 (edge 1 ε) ε)=ᶠ[𝓝[>]0]
      (fun ε=>-(edge 1 ε)^5/10+(edge 1 ε)^7/14):=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε ep e1
    unfold P2
    rw [edge_S (by norm_num) ep e1]
    ring
  have h:ContinuousAt (fun ε:ℝ=>-(edge 1 ε)^5/10+(edge 1 ε)^7/14) 0:=by unfold edge;fun_prop
  apply Filter.Tendsto.congr' eq.symm
  convert (h.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto using 2
  norm_num [edge]

theorem actual_same_energy_entropy_coefficient {L:ℝ}(lp:0<L)(G m a:ℝ)(mp:0≤m):
    Tendsto (fun ε:ℝ=>limUnder (𝓝[>](0:ℝ))
      (fun R:ℝ=>(physicalS L G m a R ε-physicalS L G m 0 R ε)/R^6))
      (𝓝[>]0) (𝓝 (-Real.pi*a^2/(105*G*L^7))):=by
  have e:(fun ε:ℝ=>limUnder (𝓝[>](0:ℝ))
      (fun R:ℝ=>(physicalS L G m a R ε-physicalS L G m 0 R ε)/R^6))=ᶠ[𝓝[>]0]
      (fun ε=>(Real.pi*L^3/G)*chargeP L a*P2 (edge 1 ε) ε):=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε ep e1
    exact (regulated_charge_slope lp G m a mp ep e1).limUnder_eq
  apply Filter.Tendsto.congr' e.symm
  convert (tendsto_const_nhds (x:=(Real.pi*L^3/G)*chargeP L a)).mul charge_primitive_UV using 2
  unfold chargeP
  by_cases h:G=0 <;> simp [h] <;> field_simp [lp.ne',h]
  <;>ring

#print axioms small_ball_charge
#print axioms actual_same_energy_entropy_coefficient
end AdS5CFT4.Moduli.ChargedBall
