import AdS5CFT4.Gauge.AxionScreenGreenSource
/-! True endpoint limits of the actual compact-source Green inverse:
normalizable u⁴ coefficient and finite horizon value, plus regular zero
horizon current. This is not an all-source compactness theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem log_small_jet:HasDerivAt (fun x:ℝ=>-log (1-x)/4) (1/4) 0:=by
  have D:HasDerivAt (fun x:ℝ=>1-x) (-1) 0:=by
    convert ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' 0)) using 1 <;>first | rfl | norm_num
  convert ((Real.hasDerivAt_log (show (1-0:ℝ)≠0 by norm_num)).comp 0 D).const_mul (-1/4) using 1
  · funext t;change -log (1-t)/4=(-1/4)*log (1-t);ring
  · norm_num

theorem kappa_uv:Tendsto (fun u=>kappa u/u^4) (𝓝[>] (0:ℝ)) (𝓝 (1/4)):=by
  have L:Tendsto (fun x:ℝ=> (-log (1-x)/4)/x) (𝓝[>] (0:ℝ)) (𝓝 (1/4)):=by
    simpa [div_eq_mul_inv,mul_comm] using log_small_jet.tendsto_slope_zero_right
  have U:Tendsto (fun u:ℝ=>u^4) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · simpa using ε_limit.pow 4
    · filter_upwards [self_mem_nhdsWithin] with u (h:0<u);change 0<u^4;exact pow_pos h 4
  simpa [Function.comp_def,kappa] using L.comp U

theorem actual_response_uv {src:ℝ→ℝ}(S:CompactSource src):
    Tendsto (fun u=>response src u/u^4) (𝓝[>] (0:ℝ)) (𝓝 ((∫v in (0:ℝ)..1,src v)/4)):=by
  have L:=kappa_uv.mul_const (∫v in (0:ℝ)..1,src v)
  apply (show Tendsto (fun u=>kappa u/u^4*(∫v in (0:ℝ)..1,src v)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫v in (0:ℝ)..1,src v)/4)) by convert L using 1 <;>ring).congr'
  have E:∀ᶠ u:ℝ in 𝓝[>] 0,u<S.a:=nhdsWithin_le_nhds (Iio_mem_nhds S.a0)
  filter_upwards [self_mem_nhdsWithin,E] with u (h:0<u) hu
  rw [compact_uv S h hu];ring

theorem actual_response_horizon {src:ℝ→ℝ}(S:CompactSource src):
    Tendsto (response src) (𝓝[<] (1:ℝ)) (𝓝 (∫v in (0:ℝ)..1,kappa v*src v)):=by
  apply tendsto_const_nhds.congr'
  have E:∀ᶠ u:ℝ in 𝓝[<] 1,S.b<u:=nhdsWithin_le_nhds (Ioi_mem_nhds S.b1)
  filter_upwards [self_mem_nhdsWithin,E] with u (h:u<1) hu
  exact (compact_horizon S hu h).symm

theorem response_zero_current {src:ℝ→ℝ}(S:CompactSource src){u:ℝ}(hu:S.b<u)(h1:u<1):
    p u*deriv (response src) u=0:=by
  have A:0<u:=(S.a0.trans_le S.ab).trans hu
  rw [(response_jet S A h1).deriv,←mul_assoc,kappa_flux A h1,one_mul,tailSource]
  rw [show (∫v in u..1,src v)=∫v in u..1,(0:ℝ) from intervalIntegral.integral_congr (fun v hv=>
    S.zero_right v (hu.trans_le (show v∈Icc u 1 by simpa [uIcc_of_le h1.le] using hv).1))]
  simp
#print axioms kappa_uv
#print axioms actual_response_uv
#print axioms actual_response_horizon
#print axioms response_zero_current
end AdS5CFT4.Gauge.AxionScreen
