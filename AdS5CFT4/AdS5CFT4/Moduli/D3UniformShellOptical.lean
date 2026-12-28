import AdS5CFT4.Moduli.D3UniformShellWave
import AdS5CFT4.Moduli.D3CausalCurve

/-! The classical continuous-shell null radial travel clock is finite,
unlike a genuine localized D3 point throat. Here the actual continuous
source shell (not a generic multipole average) has H=Q/max(R,r)^4.
The literal radial future null curve and cutoff time integral verify
the finite optical depth from its regular interior centre to the
asymptotic AdS boundary. No assertion about spectra follows solely
from this optical length. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open MeasureTheory Set Filter Real Causal
open scoped Topology Interval

def optical (Q R r:ℝ):ℝ := sqrt (radialWarp Q R r)

theorem optical_eq {Q R:ℝ}(Qp:0<Q)(Rp:0<R)(r:ℝ):
    optical Q R r=sqrt Q/(max R r)^2 := by
  unfold optical radialWarp
  rw [sqrt_div Qp.le,show (max R r)^4=((max R r)^2)^2 by ring,
    sqrt_sq (sq_nonneg _)]

theorem optical_cont (Q:ℝ){R:ℝ}(Rp:0<R):Continuous (optical Q R) := by
  unfold optical radialWarp
  have P : Continuous (fun r:ℝ ↦ (max R r)^4) := by fun_prop
  exact (continuous_const.div P (fun r ↦ pow_ne_zero 4 (Rp.trans_le (le_max_left _ _)).ne')).sqrt

def shellClock (Q R r:ℝ):ℝ := ∫ t in (0:ℝ)..r,optical Q R t

theorem actual_clock {R:ℝ}(Rp:0<R)(Q r:ℝ):
    HasDerivAt (shellClock Q R) (optical Q R r) r := by
  have H:=optical_cont Q Rp
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable _ _)
    H.stronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt

/-- Actual D3 radial null tangent in the fixed unit transverse direction.
It extends through the uniform source shell at continuous H. -/
theorem true_radial_null {Q R:ℝ}(Qp:0<Q)(Rp:0<R)(r:ℝ)
    (u:D3Transverse)(un:‖u‖=1):
    let H:=radialWarp Q R r
    d3MetricPair H (fourVelocity (optical Q R r) 0) (fourVelocity (optical Q R r) 0) u u=0 ∧
      0<optical Q R r ∧
      HasDerivAt (shellClock Q R) (optical Q R r) r := by
  let H:=radialWarp Q R r
  have Hp:=radialWarp_pos Qp Rp r
  have S:0<sqrt H:=sqrt_pos.2 Hp
  refine ⟨?_,S,actual_clock Rp Q r⟩
  rw [d3MetricPair,minkowski_velocity,real_inner_self_eq_norm_sq,un,one_pow,mul_one,norm_zero,
    zero_pow (by norm_num:2≠0),zero_sub]
  change (sqrt H)⁻¹*(-(sqrt H)^2)+sqrt H=0
  field_simp [S.ne'] <;>ring

theorem shellClock_inside {Q R r:ℝ}(Qp:0<Q)(Rp:0<R)(r0:0≤r)(ri:r≤R):
    shellClock Q R r=sqrt Q*r/R^2 := by
  unfold shellClock
  have H : (∫ t in (0:ℝ)..r,optical Q R t)=∫ _ in (0:ℝ)..r,sqrt Q/R^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le r0] at ht
    rw [optical_eq Qp Rp,max_eq_left (ht.2.trans ri)]
  rw [H,intervalIntegral.integral_const]
  simp [smul_eq_mul];ring

theorem shellClock_outside {Q R r:ℝ}(Qp:0<Q)(Rp:0<R)(ro:R≤r):
    shellClock Q R r=sqrt Q*(2/R-1/r) := by
  have rp:=Rp.trans_le ro
  have H:=optical_cont Q Rp
  unfold shellClock
  rw [←intervalIntegral.integral_add_adjacent_intervals (H.intervalIntegrable 0 R) (H.intervalIntegrable R r)]
  have E : (∫ t in R..r,optical Q R t)=sqrt Q*(1/R-1/r) := by
    have A : (∫ t in R..r,optical Q R t)=∫ t in R..r,sqrt Q/t^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ro] at ht
      rw [optical_eq Qp Rp,max_eq_right ht.1]
    rw [A]
    have B : ContinuousOn (fun t:ℝ ↦ sqrt Q/t^2) (uIcc R r) := by
      rw [uIcc_of_le ro]
      exact continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun t ht ↦ pow_ne_zero 2 (Rp.trans_le ht.1).ne')
    have D(t:ℝ)(ht:t∈uIcc R r):HasDerivAt (fun t:ℝ ↦ -(sqrt Q)/t)
        (sqrt Q/t^2) t := by
      rw [uIcc_of_le ro] at ht
      simpa using! (hasDerivAt_const t (-(sqrt Q))).div (hasDerivAt_id t)
        (Rp.trans_le ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D B.intervalIntegrable]
    ring
  rw [E]
  change shellClock Q R R+sqrt Q*(1/R-1/r)=_
  rw [shellClock_inside Qp Rp Rp.le le_rfl]
  field_simp [Rp.ne',rp.ne'] <;>ring

theorem finite_total_optical_depth {Q R:ℝ}(Qp:0<Q)(Rp:0<R):
    Tendsto (shellClock Q R) atTop (𝓝 (2*sqrt Q/R)) := by
  have H:=((tendsto_const_nhds (x:=(2/R))).sub (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul (sqrt Q)
  have E:sqrt Q*(2/R-0)=2*sqrt Q/R:=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop R] with r hr
  rw [shellClock_outside Qp Rp hr]
  simp [one_div]

#print axioms true_radial_null
#print axioms shellClock_outside
#print axioms finite_total_optical_depth
end AdS5CFT4.Moduli.UniformShell
