import AdS5CFT4.Gauge.HYTensorMetric
/-! # Reconstructed finite horizon and true relative tensor coefficients -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Set Filter Row
open scoped Topology
attribute [local irreducible] F D primitive metric metricC
set_option maxHeartbeats 400000 in
theorem horizon_grad (i:Row):Tendsto (deriv (metric i)) (𝓝[>] 1) (𝓝 (-(J i 1/4))):=by
  have p:ContinuousAt (primitive i) 1:=(primitive_d i (by norm_num:0<(1:ℝ))).continuousAt
  have q:ContinuousAt w 1:=by unfold w;fun_prop
  have j:Tendsto (fun r:ℝ=>J i r) (𝓝[>] 1) (𝓝 (J i 1)):=by
    have F1:ContinuousAt F 1:=(F_d (r:=1) (by norm_num)).continuousAt
    have D1:ContinuousAt D 1:=by unfold D;fun_prop (disch:=norm_num)
    have u:ContinuousAt (fun t:ℝ=>t) 1:=continuous_id.continuousAt
    have c:ContinuousAt (J i) 1:=by
      cases i
      · unfold J;exact (((u.pow 2).const_mul 3).mul F1 |>.add (((u.pow 3).const_mul 2).mul D1)).sub u
      · unfold J;exact (((u.pow 2).const_mul 3).mul F1 |>.add (((u.pow 4).const_sub 1).mul u |>.mul (D1.pow 2))).sub u
      · unfold J;exact (((u.const_mul 2).add (((u.pow 2).const_mul 6).mul F1)).add (((u.pow 3).const_mul 4).mul D1))
      · unfold J;exact (continuousAt_const.div (u.pow 3) (by norm_num)).sub (u.const_mul 4)
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have h:Tendsto (fun r:ℝ=>-primitive i r/w r) (𝓝[>] 1) (𝓝 (-(J i 1/4))):=by
    apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun r=> -J i r) (g':=fun r=>5*r^4-1)
    · filter_upwards [self_mem_nhdsWithin] with r (hr:1<r);exact (primitive_d i (zero_lt_one.trans hr)).neg
    · filter_upwards with r;unfold w
      apply ((hasDerivAt_id r).mul ((hasDerivAt_pow 4 r).sub_const 1)).congr_deriv;simp [id_eq] <;>ring
    · filter_upwards [self_mem_nhdsWithin] with r (hr:1<r)
      have v:1<r^4:=one_lt_pow₀ hr (n:=4) (by decide);linarith
    · simpa [primitive_horizon] using (p.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))).neg
    · simpa [w] using q.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    · have c:ContinuousAt (fun r:ℝ=>5*r^4-1) 1:=by fun_prop
      have e:=j.neg.div (c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))) (by norm_num)
      change Tendsto (fun r:ℝ=> -J i r/(5*r^4-1)) _ _ at e
      convert e using 2 <;>norm_num [neg_div]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:1<r)
  have nz:w r≠0:=mul_ne_zero (zero_lt_one.trans hr).ne' (sub_ne_zero.mpr (one_lt_pow₀ hr (n:=4) (by decide)).ne')
  exact (eq_div_iff nz).mpr (by linear_combination -(radial_flux i hr)) |>.symm
theorem relative_readout (i:Row):
    Tendsto (fun t:ℝ=>4*(metricC i t-ct i*t^2/2)/t^4) (𝓝[>] 0) (𝓝 (transport i)):=by
  have a:=(coefficient i).const_mul 4
  convert a using 2 <;>ring
#print axioms horizon_grad
#print axioms relative_readout
end AdS5CFT4.Gauge.FluidGravity

