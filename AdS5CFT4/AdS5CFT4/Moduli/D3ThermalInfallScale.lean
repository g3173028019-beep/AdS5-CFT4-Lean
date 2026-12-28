import AdS5CFT4.Moduli.D3ThermalInfallRadius
/-! Exact release time is independent of the single-probe tension. At
large vacuum W mass (large release radius) the proper time grows like
L(r0/H)^4. The near-horizon time goes to zero. These are classical probe
results at fixed black-brane radius, not a finite-N relaxation theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology

theorem exact_release_time {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):
    fallTime T L H R0=L*R0^4*w H R0*(1+w H R0)/(2*H^4):=by
  have rp:=hp.trans rr
  have s:=fallScale_pos tp lp hp rr
  have q:=w_pos hp rr
  have q1:=w_lt_one hp rr.le
  have h:w H R0^2=1-H^4/R0^4:=by rw [w_sq hp rr.le,blackFactor,div_pow]
  have hh:H^4=R0^4*(1-w H R0^2):=by field_simp [rp.ne'] at h;linarith
  have diff:2*cost T L H-2*releaseE T L H R0=T*H^8/(L^4*R0^4*(1+w H R0)^2):=by
    have v:=rational_renFree lp hp rr.le T
    unfold renFree at v
    unfold releaseE
    calc _= -2*(staticFree T L H R0-cost T L H):=by ring
      _=_:=by rw [v];field_simp [lp.ne',rp.ne',show 1+w H R0≠0 by positivity] <;>ring
  have k:fallScale T L H R0=4*H^8/(L^2*R0^4*(1+w H R0)^2):=by
    unfold fallScale gapSlope
    rw [diff]
    field_simp [tp.ne',lp.ne',rp.ne',show 1+w H R0≠0 by positivity]
    <;>ring
  unfold fallTime
  apply (sqrt_eq_iff_eq_sq (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp.le rr.le 4)) s.le) (by positivity)).mpr
  have e:R0^4-H^4=R0^4*w H R0^2:=by linarith only [hh]
  rw [k,e]
  field_simp [lp.ne',hp.ne',rp.ne',show 1+w H R0≠0 by positivity]
  <;>ring

theorem UV_release_scale {T L H:ℝ}(tp:0<T)(lp:0<L)(hp:0<H):
    Tendsto (fun R0=>fallTime T L H R0/R0^4) atTop (𝓝 (L/H^4)):=by
  have d:=(((w_UV H).mul ((w_UV H).const_add 1)).const_mul L).div_const (2*H^4)
  have e:L*(1*(1+1))/(2*H^4)=L/H^4:=by ring
  rw [e] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop H] with R0 rr
  rw [exact_release_time tp lp hp rr]
  change L*(w H R0*(1+w H R0))/(2*H^4)=_
  field_simp [(hp.trans rr).ne',hp.ne'] <;>ring
#print axioms exact_release_time
#print axioms UV_release_scale
end AdS5CFT4.Moduli.ThermalProbe
