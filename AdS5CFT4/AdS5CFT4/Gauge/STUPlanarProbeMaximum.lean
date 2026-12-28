import AdS5CFT4.Gauge.STUPlanarProbeBarrier
/-! A real attained positive finite probe-grand-potential barrier,
not merely a sign-changing algebraic candidate. Compact radial
continuity follows from the actual DBI profile. This does not
assert a Euclidean bounce or tunneling rate. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUPlanarProbe
open Real Filter Set
open scoped Topology
theorem actual_continuous_at {q h T r:ℝ}(hq:0≤q)(hh:0<h)(hr:0<r):
    ContinuousAt (potential q h T) r:=by
  have C:ContinuousAt (fun t:ℝ=>h^6/((h^2+q)*t^2)) r:=by
    apply continuousAt_const.div ((continuousAt_id.pow 2).const_mul (h^2+q))
    exact mul_ne_zero (by positivity : h^2+q≠0) (pow_ne_zero _ hr.ne')
  have D:ContinuousAt (fun t:ℝ=>t^2-(μ q h)^2-h^6/((h^2+q)*t^2)) r:=
    ((continuousAt_id.pow 2).sub continuousAt_const).sub C
  have E:ContinuousAt (grandE q h) r:=by
    apply D.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact E_explicit hq hh ht
  have F:ContinuousAt (fun t=>sqrt (grandE q h t)) r:=continuous_sqrt.continuousAt.comp E
  unfold potential Ct
  exact (((continuousAt_id.pow 3).mul F).sub ((continuousAt_id.pow 4).sub continuousAt_const)).const_mul T
theorem attained_positive_barrier {q h T:ℝ}(hq:0<q)(hh:0<h)(ht:0<T):
    ∃r, h<r ∧ r^2<crossing q h ∧ 0<potential q h T r ∧
      ∀t≥h,potential q h T t≤potential q h T r:=by
  let R:=sqrt (crossing q h)
  have C:=crossing_exterior hq hh
  have RP:0<R:=sqrt_pos.mpr ((sq_nonneg h).trans_lt C)
  have RS:R^2=crossing q h:=sq_sqrt ((sq_nonneg h).trans C.le)
  have hr:h<R:=by
    by_contra! H
    nlinarith only [C,RS,mul_nonneg (sub_nonneg.mpr H) (show 0≤h+R by positivity)]
  have Z:potential q h T R=0:=(true_crossing hq hh ht hr).2.1.mpr RS
  have cont:ContinuousOn (potential q h T) (Icc h R):=by
    intro r rH
    exact (actual_continuous_at hq.le hh (hh.trans_le rH.1)).continuousWithinAt
  obtain ⟨r,rm,M⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le) cont
  let m:=(h+R)/2
  have mp:h<m:=by unfold m;linarith
  have mq:m<R:=by unfold m;linarith
  have ms:m^2<crossing q h:=by
    rw [←RS]
    nlinarith only [mul_pos (sub_pos.mpr mq) (show 0<m+R by positivity [hh.trans mp])]
  have MV:= (true_crossing hq hh ht mp).1.mpr ms
  have MR:0<potential q h T r:=MV.trans_le (M ⟨mp.le,mq.le⟩)
  have lo:h<r:=by
    by_contra! H
    have eq:r=h:=le_antisymm H rm.1
    rw [eq,actual_horizon_zero hq.le hh] at MR
    exact lt_irrefl _ MR
  have hi:r<R:=by
    by_contra! H
    have eq:r=R:=le_antisymm rm.2 H
    rw [eq,Z] at MR
    exact lt_irrefl _ MR
  refine ⟨r,lo,?_,MR,?_⟩
  · rw [←RS]
    nlinarith only [mul_pos (sub_pos.mpr hi) (show 0<r+R by positivity [hh.trans lo])]
  · intro t th
    by_cases tR:t≤R
    · exact M ⟨th,tR⟩
    · have H:R<t:=lt_of_not_ge tR
      have TS:crossing q h<t^2:=by rw [←RS];nlinarith only [mul_pos (sub_pos.mpr H) (show 0<R+t by positivity [hh.trans_le th])]
      exact ((true_crossing hq hh ht (hr.trans H)).2.2.mpr TS).le.trans MR.le
#print axioms actual_continuous_at
#print axioms attained_positive_barrier
end AdS5CFT4.Gauge.STUPlanarProbe
