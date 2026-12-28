import AdS5CFT4.Gauge.ThermalInstantonShell
/-! Genuine normalizable UV response and divergent *uncut*
horizon log profile. At a proper exterior source the selected
shell instead has an exactly constant inner field. The regularity
statement concerns the scalar, not the otherwise regular
Einstein black-brane metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set
open scoped Topology
theorem arg_horizon_limit {H:ℝ}(hH:0<H):
    Tendsto (logArg H) (𝓝[>] H) (𝓝[>] (0:ℝ)):=by
  have C:ContinuousAt (logArg H) H:=by
    unfold logArg
    have P:ContinuousAt (fun r:ℝ=>r^4) H:=by fun_prop
    have V:ContinuousAt (fun r:ℝ=>H^4/r^4) H:=continuousAt_const.div P (show (fun r:ℝ=>r^4) H≠0 from pow_ne_zero 4 hH.ne')
    exact continuousAt_const.sub V
  have E:logArg H H=0:=by unfold logArg;field_simp [hH.ne'];ring
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · rw [←E]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (arg_range hH hr).1
theorem uncut_horizon_log {L H:ℝ}(hL:0<L)(hH:0<H):
    Tendsto (green L H) (𝓝[>] H) atTop:=by
  have T:=tendsto_log_nhdsGT_zero.comp (arg_horizon_limit hH)
  have N:-(L^5)/(4*H^4)<0:=div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hL 5)) (by positivity)
  exact T.const_mul_atBot_of_neg N
theorem singular_homogeneous {gs Q L H:ℝ}(hQ:0<Q)(hL:0<L)(hH:0<H):
    Tendsto (fun r=>gs+Q*green L H r) (𝓝[>] H) atTop:=
  tendsto_atTop_add_const_left _ gs ((uncut_horizon_log hL hH).const_mul_atTop hQ)
theorem uv_log_linear(H:ℝ):
    Tendsto (fun t:ℝ=>-log (1-H^4*t)/t) (𝓝[>] 0) (𝓝 (H^4)):=by
  have D:HasDerivAt (fun t:ℝ=>-log (1-H^4*t)) (H^4) 0:=by
    have J:=((hasDerivAt_id' (0:ℝ)).const_mul (H^4)).const_sub 1
    have A:HasDerivAt (fun t:ℝ=>1-H^4*t) (-H^4) 0:=by simpa using J
    convert (A.log (by norm_num)).neg using 1 <;>simp
  have T:=D.tendsto_slope_zero_right
  simpa [div_eq_mul_inv,mul_comm] using T
theorem uv_inv4:
    Tendsto (fun r:ℝ=>1/r^4) atTop (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have T:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4
    simpa [one_div,inv_pow] using T
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change 0<1/r^4
    positivity
theorem green_uv_coefficient {L H:ℝ}(hL:0<L)(hH:0<H):
    Tendsto (fun r:ℝ=>r^4*green L H r) atTop (𝓝 (L^5/4)):=by
  have T:=((uv_log_linear H).comp uv_inv4).const_mul (L^5/(4*H^4))
  have E:L^5/(4*H^4)*H^4=L^5/4:=by field_simp [hH.ne']
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  change L^5/(4*H^4)*(-log (1-H^4*(1/r^4))/(1/r^4))=r^4*green L H r
  have R:=lt_trans hH hr
  unfold green logArg
  rw [show H^4*(1/r^4)=H^4/r^4 by ring]
  field_simp [R.ne',hH.ne']
theorem green_uv_value {L H:ℝ}(hL:0<L)(hH:0<H):
    Tendsto (green L H) atTop (𝓝 0):=by
  have V:= (green_uv_coefficient hL hH).mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4)
  rw [zero_pow (by norm_num:4≠0),mul_zero] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change r^4*green L H r*(r⁻¹)^4=green L H r
  field_simp [hr.ne']
theorem actual_shell_uv {gs Q L H a:ℝ}(hL:0<L)(hH:0<H):
    Tendsto (field gs Q L H a) atTop (𝓝 gs) ∧
    Tendsto (fun r:ℝ=>r^4*(field gs Q L H a r-gs)) atTop (𝓝 (Q*L^5/4)):=by
  constructor
  · have A:=((green_uv_value hL hH).const_mul Q).const_add gs
    rw [mul_zero,add_zero] at A
    apply A.congr'
    filter_upwards [eventually_ge_atTop a] with r hr
    exact (outer hr).symm
  · have A:=(green_uv_coefficient hL hH).const_mul Q
    have E:Q*(L^5/4)=Q*L^5/4:=by ring
    rw [E] at A
    apply A.congr'
    filter_upwards [eventually_ge_atTop a] with r hr
    rw [outer hr]
    ring
#print axioms uncut_horizon_log
#print axioms actual_shell_uv
end AdS5CFT4.Gauge.ThermalInstanton
