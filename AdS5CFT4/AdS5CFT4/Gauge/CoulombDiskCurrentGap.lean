import AdS5CFT4.Gauge.CoulombDiskCurrentEquation
import AdS5CFT4.Moduli.RGDiskGapRayleigh
/-! Common SO(4)/SO(2) Schrödinger quadratic mass-gap threshold.
The actual vector potential was obtained independently from the
Maxwell kinetic term. Reuse the old TT compact test bump integrals
and upper comparison, not the TT physical equation. No proof of
the complete continuous spectral measure or global boundary
Green's function is claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskCurrent
open Real Set Filter MeasureTheory
open AdS5CFT4.Moduli.RGWall.Disk.CB
open AdS5CFT4.Moduli.RenyiRebuilt (bump dbump)
open scoped Topology Interval

theorem below_tensor {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    commonV L a z ≤ schrodinger L a z:=by
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have cp:=cosh_pos (k L a*z)
  have E:3/(4*sinh (k L a*z)^2*cosh (k L a*z)^2)=
      3/(4*sinh (k L a*z)^2)-3/(4*cosh (k L a*z)^2):=by
    field_simp [sp.ne',cp.ne']
    nlinarith [cosh_sq_sub_sinh_sq (k L a*z)]
  rw [actual_schrodinger hl ha hz]
  unfold commonV
  rw [E]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have H:0≤12/(4*sinh (k L a*z)^2)+4/(4*cosh (k L a*z)^2):=by positivity
  have F:(1+15/(4*sinh (k L a*z)^2)+1/(4*cosh (k L a*z)^2))-
      (1+(3/(4*sinh (k L a*z)^2)-3/(4*cosh (k L a*z)^2)))=
      12/(4*sinh (k L a*z)^2)+4/(4*cosh (k L a*z)^2):=by ring
  rw [←F] at H
  exact sub_nonneg.mp H

theorem common_tail {L a:ℝ}(hl:0<L)(ha:0<a):
    Tendsto (commonV L a) atTop (𝓝 (k L a^2)):=by
  apply tendsto_order.2
  constructor
  · intro l h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact h.trans (common_gap hl ha hz)
  · intro l h
    filter_upwards [(tail_gap hl ha).eventually (eventually_lt_nhds h),
      eventually_gt_atTop (0:ℝ)] with z H hz
    exact (below_tensor hl ha hz).trans_lt H

theorem common_cont {L a R B:ℝ}(hl:0<L)(ha:0<a)(hr:0<R)(hb:0≤B):
    ContinuousOn (commonV L a) (Icc R (R+B)):=by
  have S:Continuous (fun z=>sinh (k L a*z)):=by fun_prop
  have C:Continuous (fun z=>cosh (k L a*z)):=by fun_prop
  have J:ContinuousOn (fun z=>3/(4*sinh (k L a*z)^2*cosh (k L a*z)^2)) (Icc R (R+B)):=by
    apply continuousOn_const.div ((S.pow 2).const_mul 4 |>.mul (C.pow 2)).continuousOn
    intro z hz
    have sp:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) (hr.trans_le hz.1))
    change 4*sinh (k L a*z)^2*cosh (k L a*z)^2≠0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sq_pos_of_pos sp).ne') (sq_pos_of_pos (cosh_pos _)).ne'
  exact (J.const_add 1).const_mul _

def vectorRayleigh(L a R B:ℝ):ℝ:=
    (∫z in R..R+B,trialD R B z^2+commonV L a z*trial R B z^2)/
      (∫z in R..R+B,trial R B z^2)

theorem true_bounds {L a R B:ℝ}(hl:0<L)(ha:0<a)(hr:0<R)(hb:0<B):
    k L a^2≤vectorRayleigh L a R B ∧ vectorRayleigh L a R B≤Rayleigh L a R B:=by
  have tr:Continuous (trial R B):=by unfold trial bump;fun_prop
  have td:Continuous (trialD R B):=by unfold trialD dbump;fun_prop
  have K:=common_cont hl ha hr hb.le
  have T:=schrodinger_cont hl ha hr hb.le
  have ab:R≤R+B:=by linarith
  have I1:IntervalIntegrable (fun z=>trial R B z^2) MeasureTheory.volume R (R+B):=(tr.pow 2).intervalIntegrable _ _
  have I2:IntervalIntegrable (fun z=>trialD R B z^2) MeasureTheory.volume R (R+B):=(td.pow 2).intervalIntegrable _ _
  have I3:IntervalIntegrable (fun z=>commonV L a z*trial R B z^2) MeasureTheory.volume R (R+B):=
    (K.mul (tr.pow 2).continuousOn).intervalIntegrable_of_Icc ab
  have I4:IntervalIntegrable (fun z=>schrodinger L a z*trial R B z^2) MeasureTheory.volume R (R+B):=
    (T.mul (tr.pow 2).continuousOn).intervalIntegrable_of_Icc ab
  have low:(∫z in R..R+B,k L a^2*trial R B z^2)≤∫z in R..R+B,commonV L a z*trial R B z^2:=by
    apply intervalIntegral.integral_mono_on ab (I1.const_mul _) I3
    intro z hz
    exact mul_le_mul_of_nonneg_right (common_gap hl ha (hr.trans_le hz.1)).le (sq_nonneg _)
  have high:(∫z in R..R+B,commonV L a z*trial R B z^2)≤∫z in R..R+B,schrodinger L a z*trial R B z^2:=by
    apply intervalIntegral.integral_mono_on ab I3 I4
    intro z hz
    exact mul_le_mul_of_nonneg_right (below_tensor hl ha (hr.trans_le hz.1)) (sq_nonneg _)
  have jp:0<B/630:=by positivity
  rw [intervalIntegral.integral_const_mul,actual_trial_norm hb] at low
  unfold vectorRayleigh Rayleigh
  rw [intervalIntegral.integral_add I2 I3,intervalIntegral.integral_add I2 I4,
    actual_trial_norm hb,actual_trial_grad hb]
  constructor
  · exact (le_div_iff₀ jp).mpr (by linarith [show 0≤2/(105*B) by positivity])
  · exact div_le_div_of_nonneg_right (add_le_add (le_refl _) high) jp.le

theorem sharp_threshold {L a:ℝ}(hl:0<L)(ha:0<a):
    Tendsto (fun b=>vectorRayleigh L a b b) atTop (𝓝 (k L a^2)):=by
  apply tendsto_order.2
  constructor
  · intro l h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact h.trans_le (true_bounds hl ha hb hb).1
  · intro l h
    filter_upwards [(mass_gap_sharp hl ha).eventually (eventually_lt_nhds h),
      eventually_gt_atTop (0:ℝ)] with b H hb
    exact (true_bounds hl ha hb hb).2.trans_lt H

#print axioms common_tail
#print axioms true_bounds
#print axioms sharp_threshold
end AdS5CFT4.Gauge.CoulombDiskCurrent
