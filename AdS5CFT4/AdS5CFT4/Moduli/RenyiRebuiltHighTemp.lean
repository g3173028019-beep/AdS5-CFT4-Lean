import AdS5CFT4.Moduli.RenyiRebuiltFreeModes
/-! Independently normalized strong/free high-temperature ordinary
replica limit. Distinct regimes, not an all-coupling equality. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
theorem qH_limit:Tendsto (fun q=>q*H q) (𝓝[>] 0) (𝓝 (1/2)):=by
  have C:Continuous (fun q:ℝ=>(1+sqrt (1+8*q^2))/4):=by fun_prop
  have J:=C.continuousAt (x:=0).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num at J
  apply J.congr';filter_upwards [self_mem_nhdsWithin] with q (qp:0<q)
  unfold H;field_simp [qp.ne'] <;>ring
theorem H_high:Tendsto H (𝓝[>] 0) atTop:=by
  have j:= (tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0:ℝ)<1/2 by norm_num))
  apply tendsto_atTop_mono' _ _ j
  filter_upwards [self_mem_nhdsWithin] with q (qp:0<q)
  unfold H;rw [show (1/2:ℝ)*q⁻¹=1/(2*q) by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have d:1≤sqrt (1+8*q^2):=by simpa using sqrt_le_sqrt (show (1:ℝ)≤1+8*q^2 by linarith [sq_nonneg q])
  nlinarith only [mul_nonneg (sub_nonneg.mpr d) qp.le]
theorem ratio_large:Tendsto (fun h=>ratioH h/h^3) atTop (𝓝 (1/4)):=by
  let p:=fun t:ℝ=>(1+t)*(1+2*t^2)/(2*(2+t))
  have c:ContinuousAt p 0:=by unfold p;fun_prop (disch:=norm_num)
  have J:=c.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun h:ℝ=>h⁻¹) atTop (𝓝 0))
  norm_num [p] at J
  apply J.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with h hp
  change (1+h⁻¹)*(1+2*(h⁻¹)^2)/(2*(2+h⁻¹))=ratioH h/h^3
  unfold ratioH
  field_simp [hp.ne',show 2*h+1≠0 by positivity,show 2+h⁻¹≠0 by positivity] <;>ring
theorem strong_high_temperature:Tendsto (fun q=>q^3*ratio q) (𝓝[>] 0) (𝓝 (1/32)):=by
  have j:= (qH_limit.pow 3).mul (ratio_large.comp H_high)
  norm_num at j
  apply j.congr';filter_upwards [self_mem_nhdsWithin] with q (qp:0<q)
  change (q*H q)^3*(ratioH (H q)/(H q)^3)=_
  unfold ratio;field_simp [(hpos qp).ne'] <;>ring
theorem weak_high_temperature:Tendsto (fun q=>q^3*edgeRestored q) (𝓝[>] 0) (𝓝 (1/24)):=by
  have c:ContinuousAt (fun q:ℝ=>(q+1)*(7*q^2+1)/24+q^3/3) 0:=by fun_prop
  have h:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with q (qp:0<q)
  unfold edgeRestored propagating;field_simp [qp.ne'] <;>ring
theorem independent_ratio_high:Tendsto (fun q=>ratio q/edgeRestored q) (𝓝[>] 0) (𝓝 (3/4)):=by
  have j:=strong_high_temperature.div weak_high_temperature (by norm_num : 1/24≠(0:ℝ))
  norm_num at j
  apply j.congr';filter_upwards [self_mem_nhdsWithin] with q (qp:0<q)
  have z:edgeRestored q≠0:=by unfold edgeRestored propagating;positivity
  change q^3*ratio q/(q^3*edgeRestored q)=_
  field_simp [qp.ne',z] <;>ring
#print axioms strong_high_temperature
#print axioms weak_high_temperature
#print axioms independent_ratio_high
end AdS5CFT4.Moduli.RenyiRebuilt
