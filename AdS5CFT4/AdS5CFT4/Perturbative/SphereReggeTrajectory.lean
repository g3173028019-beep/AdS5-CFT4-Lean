import AdS5CFT4.Perturbative.SphereReggeReflection

/-! The actual flat closed-string trajectory in the selected
nonvanishing external polarization: if the separate R⁴ tensor
prefactor P(s) has |P(s)|/s⁴→c>0, the preceding independently
measured scalar Regge limit gives exponent j=2−2b.
This isolates the state/polarization input, with no claim that every
polarization carries the same nonzero leading tensor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter Set
open scoped Topology

def reggeTensorAmplitude (P:ℝ→ℝ)(b s:ℝ):ℝ:=P s*amplitude b s

theorem tensor_Regge_limit {b r c:ℝ}(hb:0<b)(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0)
    (P:ℝ→ℝ)(H:Tendsto (fun n:ℕ=>|P (ray r n)|/(ray r n)^4) atTop (𝓝 c)):
    Tendsto (fun n:ℕ=>(ray r n)^(2*b-2)*|reggeTensorAmplitude P b (ray r n)|) atTop
      (𝓝 (c*((Gamma b)^2*rayConstant b r))) :=by
  have L:=H.mul (true_Regge_limit hb A B C)
  apply L.congr'
  filter_upwards [(ray_tendsto r).eventually_gt_atTop (0:ℝ)] with n hp
  have E:(ray r n)^(2+2*b)=(ray r n)^(2*b-2)*(ray r n)^4:=by
    rw [show 2+2*b=(2*b-2)+4 by ring,rpow_add hp,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
  rw [reggeTensorAmplitude,abs_mul,E]
  field_simp [hp.ne']
  <;>ring

theorem true_tensor_spin {b r c:ℝ}(hb:0<b)(hc:0<c)(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0)
    (P:ℝ→ℝ)(H:Tendsto (fun n:ℕ=>|P (ray r n)|/(ray r n)^4) atTop (𝓝 c)):
    Tendsto (fun n:ℕ=>log |reggeTensorAmplitude P b (ray r n)|/log (ray r n)) atTop (𝓝 (2-2*b)):=by
  let k:=c*((Gamma b)^2*rayConstant b r)
  have hk:0<k:=mul_pos hc (true_Regge_constant_pos hb A B C)
  have L:=tensor_Regge_limit hb A B C P H
  have Z:Tendsto (fun n:ℕ=>log ((ray r n)^(2*b-2)*|reggeTensorAmplitude P b (ray r n)|)) atTop
    (𝓝 (log k)):=(continuousAt_log hk.ne').tendsto.comp L
  have V:Tendsto (fun n:ℕ=>(log (ray r n))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp (ray_tendsto r))
  have T:Tendsto (fun n:ℕ=>log ((ray r n)^(2*b-2)*|reggeTensorAmplitude P b (ray r n)|)/log (ray r n)+
      (2-2*b)) atTop (𝓝 (2-2*b)):=by
    simpa [div_eq_mul_inv] using (Z.mul V).add_const (2-2*b)
  apply T.congr'
  filter_upwards [(ray_tendsto r).eventually_gt_atTop 1,L.eventually (Ioi_mem_nhds hk)] with n hp hN
  have hpos:0<ray r n:=by linarith
  change 0<(ray r n)^(2*b-2)*|reggeTensorAmplitude P b (ray r n)| at hN
  have q:0 < |reggeTensorAmplitude P b (ray r n)|:=(mul_pos_iff_of_pos_left (rpow_pos_of_pos hpos _)).1 hN
  rw [log_mul (rpow_pos_of_pos hpos _).ne' q.ne',log_rpow hpos]
  field_simp [(log_pos hp).ne']
  ring

/-- α' normalization conversion: dimensionless b=-α' T/4 for physical
negative transfer T. The measured exponent j=2−2b therefore has the
standard flat closed-string intercept 2 and slope α'/2. -/
theorem physical_Regge_slope (α' T:ℝ):
    2-2*(-α'*T/4)=2+α'*T/2:=by ring

#print axioms tensor_Regge_limit
#print axioms true_tensor_spin
#print axioms physical_Regge_slope
end AdS5CFT4.Perturbative.Regge
