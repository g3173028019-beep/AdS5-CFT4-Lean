import AdS5CFT4.Moduli.D3FullBlackPhysicalInner
import AdS5CFT4.Moduli.D3VolumeTauNoHair
/-! Why the actual full D3 breathing trajectory is not ruled
out by the fixed asymptotically AdS no-hair theorem.
Its true boundary term U J_U diverges to +∞ at the
asymptotically flat end, while its finite regular horizon
current vanishes. This distinction is evaluated on the same
actual proper chart as the internal 10d Einstein row. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter VolumeWarp
open scoped Topology
theorem current_lower {L C B r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r)
    (hb:2*B≤r^4)(hc:C≤r^4):
    r^4/(4*L^5)≤volumeJ L C B r:=by
  rw [current_formula lp Cp rp]
  apply (le_div_iff₀ (by positivity:0<L^5*(r^4+C))).mpr
  rw [show r^4/(4*L^5)*(L^5*(r^4+C))=r^4*(r^4+C)/4 by field_simp [lp.ne']]
  nlinarith [mul_nonneg (pow_nonneg rp.le 4) (sub_nonneg.mpr hb),
    mul_nonneg (pow_nonneg rp.le 4) (sub_nonneg.mpr hc)]
theorem U_ge_one {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r)(h:L^4*exp 4≤r^4):
    1≤U L C r:=by
  have E:exp 4≤exp (4*U L C r):=by
    rw [U_exp lp Cp rp]
    apply (le_div_iff₀ (pow_pos lp 4)).mpr
    nlinarith
  have E':4≤4*U L C r:=exp_le_exp.mp E
  linarith
theorem actual_flat_UV_boundary {L C B:ℝ}(lp:0<L)(Cp:0<C):
    Tendsto (fun r=>U L C r*volumeJ L C B r) atTop atTop:=by
  have t:Tendsto (fun r:ℝ=>r^4) atTop atTop:=tendsto_pow_atTop (by decide)
  have lower:Tendsto (fun r:ℝ=>r^4/(4*L^5)) atTop atTop:=by
    simpa [div_eq_mul_inv] using t.atTop_mul_const (inv_pos.mpr (by positivity:0<4*L^5))
  apply tendsto_atTop_mono' _ _ lower
  filter_upwards [eventually_gt_atTop (0:ℝ), (t.eventually (eventually_ge_atTop (2*B))),
    (t.eventually (eventually_ge_atTop C)), (t.eventually (eventually_ge_atTop (L^4*exp 4)))] with r rp hb hc hu
  have low:=current_lower lp Cp rp hb hc
  have pos:0≤volumeJ L C B r:=(by positivity:0≤r^4/(4*L^5)).trans low
  exact low.trans (le_mul_of_one_le_left pos (U_ge_one lp Cp rp hu))
theorem actual_horizon_current {L K h:ℝ}(lp:0<L)(kp:0<K)(hp:0<h):
    volumeJ L (K^4) (h^4) h=0:=by rw [current_formula lp (pow_pos kp 4) hp,sub_self,mul_zero,zero_div]
theorem radial_atTop {L K:ℝ}(lp:0<L)(kp:0<K):Tendsto (radial L K) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  let c:=max b 1
  have cp:0<c:=zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (chartHorizon L K c)] with y hy
  exact (le_max_left b 1).trans (actual_chart_exterior lp kp cp hy).le
theorem chart_flat_UV_boundary {L K:ℝ}(lp:0<L)(kp:0<K)(h:ℝ):
    Tendsto (volumeBoundary (chartA L K) (chartf L K h) (chartU L K) (chartUp L K)) atTop atTop:=by
  unfold volumeBoundary
  rw [actual_chart_current_eq lp kp h]
  exact (actual_flat_UV_boundary (B:=h^4) lp (pow_pos kp 4)).comp (radial_atTop lp kp)
theorem chart_horizon_radius {L K h:ℝ}(lp:0<L)(kp:0<K)(hp:0<h):
    radial L K (chartHorizon L K h)=h:=by
  unfold radial chartHorizon
  rw [mul_div_cancel_left₀ (fullProper K h) (scale_positive lp kp).ne']
  have i:=inv_spec kp (fullProper K h)
  exact (fullProper_strict kp).injOn i.1 hp i.2
theorem chart_horizon_current {L K h:ℝ}(lp:0<L)(kp:0<K)(hp:0<h):
    Jvolume (chartA L K) (chartf L K h) (chartUp L K) (chartHorizon L K h)=0:=by
  rw [actual_chart_current_eq lp kp h]
  change volumeJ L (K^4) (h^4) (radial L K (chartHorizon L K h))=0
  rw [chart_horizon_radius lp kp hp]
  exact actual_horizon_current lp kp hp
#print axioms actual_flat_UV_boundary
#print axioms chart_flat_UV_boundary
#print axioms chart_horizon_current
end AdS5CFT4.Moduli.FullBlackD3
