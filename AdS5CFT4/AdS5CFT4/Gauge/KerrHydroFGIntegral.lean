import AdS5CFT4.Gauge.KerrHydroFG
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual measured quarter-order logarithmic correction:
J(y)/y^4→m(1−b²)/8 by a positive cubic integral on the shrinking
interval. No asserted Taylor coefficient or formal coordinate
series is needed. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Filter Set MeasureTheory
open scoped Topology Interval
theorem J_bound {m b y δ:ℝ}(hy:0<y)(P:∀t∈Icc (0:ℝ) y,0<lapseY m b t)
    (B:∀t∈Icc (0:ℝ) y,‖coeff m b t-coeff m b 0‖≤δ):
    ‖J m b y/(y^4)-coeff m b 0/4‖≤δ/4:=by
  have C:ContinuousOn (fun t=>correction m b t) (uIcc (0:ℝ) y):=by
    rw [uIcc_of_le hy.le]
    intro t ht
    exact (correction_cont (P t ht)).continuousWithinAt
  have I:IntervalIntegrable (correction m b) volume 0 y:=C.intervalIntegrable
  have D:Continuous (fun t:ℝ=>t^3*coeff m b 0):=by fun_prop
  have F:ContinuousOn (fun t:ℝ=>t^3*(coeff m b t-coeff m b 0)) (uIcc 0 y):=by
    rw [uIcc_of_le hy.le]
    intro t ht
    exact ((continuous_id.pow 3).continuousAt.mul ((coeff_cont (P t ht)).sub continuousAt_const)).continuousWithinAt
  have G:(∫t in (0:ℝ)..y,t^3)=y^4/4:=by rw [integral_pow];norm_num
  have H:J m b y/(y^4)-coeff m b 0/4=
      (∫t in (0:ℝ)..y,t^3*(coeff m b t-coeff m b 0))/y^4:=by
    rw [show (∫t in (0:ℝ)..y,t^3*(coeff m b t-coeff m b 0))=
      (∫t in (0:ℝ)..y,correction m b t)-(∫t in (0:ℝ)..y,t^3*coeff m b 0) by
        simp_rw [mul_sub];change (∫t in (0:ℝ)..y,correction m b t-t^3*coeff m b 0)=_;rw [intervalIntegral.integral_sub I (D.intervalIntegrable 0 y)] ]
    rw [intervalIntegral.integral_mul_const,G]
    unfold J
    field_simp [hy.ne']
  rw [H,norm_div,Real.norm_eq_abs (y^4),abs_of_nonneg (pow_nonneg hy.le _)]
  have M:(∫t in (0:ℝ)..y,‖t^3*(coeff m b t-coeff m b 0)‖)≤
      ∫t in (0:ℝ)..y,t^3*δ:=by
    have D1:Continuous (fun t:ℝ=>t^3*δ):=by fun_prop
    apply intervalIntegral.integral_mono_on hy.le F.norm.intervalIntegrable (D1.intervalIntegrable 0 y)
    intro t ht
    rw [norm_mul,Real.norm_eq_abs (t^3),abs_of_nonneg (pow_nonneg ht.1 _)]
    exact mul_le_mul_of_nonneg_left (B t ht) (pow_nonneg ht.1 _)
  have K:‖∫t in (0:ℝ)..y,t^3*(coeff m b t-coeff m b 0)‖ ≤ y^4/4*δ:=by
    have E:=(intervalIntegral.norm_integral_le_integral_norm hy.le).trans M
    rwa [intervalIntegral.integral_mul_const,G] at E
  apply (div_le_iff₀ (pow_pos hy 4)).2
  convert K using 1 <;>ring
theorem J_limit(m b:ℝ):Tendsto (fun y=>J m b y/y^4) (𝓝[>] (0:ℝ)) (𝓝 (a m b/8)):=by
  have hp:0<lapseY m b 0:=by norm_num [lapseY]
  have C:=coeff_cont hp
  have L:Continuous (lapseY m b):=by unfold lapseY;fun_prop
  obtain ⟨r,rp,R⟩:=Metric.continuousAt_iff.mp L.continuousAt (1/2) (by norm_num:0<(1:ℝ)/2)
  apply Metric.tendsto_nhds.mpr
  intro η he
  obtain ⟨s,sp,S⟩:=Metric.continuousAt_iff.mp C η he
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds rp),nhdsWithin_le_nhds (Iio_mem_nhds sp)]
    with y (hy:0<y) hr hs
  have P(t:ℝ)(ht:t∈Icc (0:ℝ) y):0<lapseY m b t:=by
    have F:=R (show dist t 0<r by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt hr)
    rw [Real.dist_eq,show lapseY m b 0=1 by norm_num [lapseY],abs_lt] at F
    linarith
  have B(t:ℝ)(ht:t∈Icc (0:ℝ) y):‖coeff m b t-coeff m b 0‖≤η:=by
    rw [←dist_eq_norm]
    exact (S (show dist t 0<s by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt hs)).le
  have E:=J_bound hy P B
  rw [coeff_zero] at E
  rw [dist_eq_norm]
  convert E.trans_lt (show η/4<η by linarith) using 1 <;>ring
theorem J_zero_limit(m b:ℝ):Tendsto (J m b) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have P:Tendsto (fun y:ℝ=>y^4) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun y:ℝ=>y^4):=by fun_prop
    simpa using C.continuousAt (x:=(0:ℝ)).continuousWithinAt.tendsto
  have E:=(J_limit m b).mul P
  simp only [mul_zero] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  have h:0<y:=hy
  field_simp [h.ne']
#print axioms J_limit
#print axioms J_zero_limit
end AdS5CFT4.Gauge.KerrHydro
