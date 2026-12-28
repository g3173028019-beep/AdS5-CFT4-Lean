import AdS5CFT4.Gauge.FreeCurrentContinuum
/-! True low-frequency limit of the free regular pair contribution.
This is not the total DC conductivity: the free current has a separate
ballistic zero-frequency measure. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeCurrent
open Real Set Filter
open scoped Topology
open AdS5CFT4.Moduli.RenyiRebuilt (bose1 fermi1)
theorem bose1_at_zero {k:ℝ}(hk:0<k):
    Tendsto (bose1 k) (𝓝[>] (0:ℝ)) (𝓝 k⁻¹):=by
  have J:HasDerivAt (fun p:ℝ=>exp (k*p)) k 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul k).exp)
  have E:Tendsto (fun p:ℝ=>(exp (k*p)-1)/p) (𝓝[>] (0:ℝ)) (𝓝 k):=by
    simpa [zero_add,mul_zero,exp_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using J.tendsto_slope_zero_right
  apply (E.inv₀ hk.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with p (hp:0<p)
  unfold bose1;rw [inv_div]
theorem fermi1_at_zero(k:ℝ):Tendsto (fermi1 k) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have E:ContinuousAt (fermi1 k) 0:=by
    unfold fermi1;fun_prop (disch:=positivity)
  have H:Tendsto (fermi1 k) (𝓝[>] (0:ℝ)) (𝓝 (fermi1 k 0)):=E.tendsto.mono_left nhdsWithin_le_nhds
  simpa [fermi1] using H
theorem actual_regular_limit(n:ℕ){T:ℝ}(hT:0<T):
    Tendsto (pairConductivity n T) (𝓝[>] (0:ℝ)) (𝓝 ((n:ℝ)*T/(12*π))):=by
  have k:0<1/(2*T):=by positivity
  have A:=(bose1_at_zero k).sub ((fermi1_at_zero (1/(2*T))).const_mul 2)
  have B:=A.const_mul ((n:ℝ)/(24*π))
  have U:Tendsto (fun p:ℝ=>(n:ℝ)*p/(16*π)) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun p:ℝ=>(n:ℝ)*p/(16*π)) 0:=by fun_prop
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have E:((n:ℝ)/(24*π))*((1/(2*T))⁻¹-2*0)+0=(n:ℝ)*T/(12*π):=by simp [one_div];ring
  have Z:=B.add U
  rw [E] at Z
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with p (hp:0<p)
  have J:=actual_excess n hT hp
  rw [continuumExcess,vacuum_sigma n hp] at J
  linarith
#print axioms actual_regular_limit
end AdS5CFT4.Gauge.FreeCurrent
