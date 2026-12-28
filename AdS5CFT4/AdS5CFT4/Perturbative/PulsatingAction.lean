import AdS5CFT4.Perturbative.PulsatingOrbit
import AdS5CFT4.Perturbative.PulsatingElliptic

/-! # True canonical action of the above-barrier pulsating orbit.
The polar angle makes one complete 2π circuit during the measured period.
The physical global-time charge is E=Tκ and canonical momentum is T dθ/dτ.
This action is the classical WKB action, not an all-loop string spectrum.
No fixed oscillator quantum identification or quantum Maslov shift imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Pulse
open Real Filter Set MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false
def action (T κ m : ℝ) := (T/(2*π))*(∫ q in 0..2*π,speed κ m q)
def energy (T κ : ℝ) := T*κ

theorem momentum_jet (T κ m q : ℝ) :
    HasDerivAt (fun p=>lag T κ q m p) (T*speed κ m q) (speed κ m q) :=
  (momenta T κ q m (speed κ m q)).2.1

theorem true_action_period {κ m : ℝ} (h : m^2<κ^2) (T : ℝ) :
    action T κ m=(1/(2*π))*(∫ t in 0..period κ m,T*(speed κ m (angle h t))^2) := by
  have A : angle h 0=0:=by
    apply (clock_mono h).injective
    rw [clock_inverse]
    simp [clock]
  have B : angle h (period κ m)=2*π:=by simpa [A] using angle_period h 0
  have C:Continuous (speed κ m):=continuous_iff_continuousAt.mpr (fun x=>(speed_jet h x).continuousAt)
  have I:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=period κ m)
    (g:=speed κ m) (fun x _=>angle_jet h x) (C.comp (clockIso h).symm.continuous).continuousOn C
  rw [A,B] at I
  unfold action
  rw [←I,intervalIntegral.integral_const_mul]
  simp only [Function.comp_apply,pow_two]
  ring

theorem speed_scaled {κ m : ℝ} (hκ : 0<κ) (q : ℝ) :
    speed κ m q=κ*Real.sqrt (1-(m^2/κ^2)*sin q^2) := by
  unfold speed radicand
  rw [show κ^2-m^2*sin q^2=κ^2*(1-m^2/κ^2*sin q^2) by field_simp [hκ.ne'] <;> ring,
      Real.sqrt_mul (sq_nonneg κ),Real.sqrt_sq (hκ.le)]

theorem elliptic_action {κ m : ℝ} (hκ:0<κ) (T : ℝ) :
    action T κ m=energy T κ*elliptic (m^2/κ^2) := by
  unfold action energy elliptic
  simp_rw [speed_scaled hκ]
  rw [intervalIntegral.integral_const_mul]
  have c : Continuous (fun q:ℝ=>Real.sqrt (1-m^2/κ^2*sin q^2)):=by fun_prop
  rw [GKP.fourfold _ c (fun q=>by simp [Real.sin_add_pi]) (fun q=>by simp [Real.sin_pi_sub])]
  ring

theorem measured_action_bound {T κ m : ℝ} (hT:0<T) (hκ:0<κ) (h:m^2<κ^2) :
    0≤energy T κ-action T κ m-T*m^2/(4*κ)-3*T*m^4/(64*κ^3) ∧
    energy T κ-action T κ m-T*m^2/(4*κ)-3*T*m^4/(64*κ^3)≤T*m^6/(2*κ^5) := by
  have h0 : 0≤m^2/κ^2:=by positivity
  have h1 : m^2/κ^2≤1:=(div_le_one (sq_pos_of_ne_zero hκ.ne')).mpr h.le
  have b:=exact_elliptic_bound h0 h1
  have ex:energy T κ-action T κ m-T*m^2/(4*κ)-3*T*m^4/(64*κ^3)=
    (T*κ)*(1-(m^2/κ^2)/4-3*(m^2/κ^2)^2/64-elliptic (m^2/κ^2)) := by
    rw [elliptic_action hκ,energy]
    field_simp [hκ.ne']
    ring
  rw [ex]
  refine ⟨mul_nonneg (by positivity) b.1,?_⟩
  exact (mul_le_mul_of_nonneg_left b.2 (by positivity)).trans_eq (by field_simp [hκ.ne'] <;> ring)

/-- Uniform finite-action control implies the leading high-energy coefficient.
This is a true classical action comparison at fixed m,T; it does not assert
Bohr–Sommerfeld exactness or map n to a chosen quantum SYM operator. -/
theorem high_energy_shift {T : ℝ} (hT : 0<T) (m : ℝ) :
    Tendsto (fun κ : ℝ=>energy T κ*(energy T κ-action T κ m)) atTop
      (𝓝 (T^2*m^2/4)) := by
  let L:=T^2*m^2/4
  let F:=fun κ:ℝ=>energy T κ*(energy T κ-action T κ m)
  have iv : Tendsto (fun κ : ℝ=>κ⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have up : Tendsto (fun κ : ℝ=>L+(3*T^2*m^4/64)*(κ⁻¹)^2+(T^2*m^6/2)*(κ⁻¹)^4) atTop (𝓝 L) := by
    simpa using (((iv.pow 2).const_mul (3*T^2*m^4/64)).const_add L).add
      ((iv.pow 4).const_mul (T^2*m^6/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [eventually_gt_atTop (|m|+1)] with κ H
    have hp:0<κ:=by linarith [abs_nonneg m]
    have hΔ:0<(κ-|m|)*(κ+|m|):=mul_pos (by linarith) (add_pos_of_pos_of_nonneg hp (abs_nonneg m))
    have hb:m^2<κ^2:=by nlinarith only [sq_abs m,hΔ]
    have b:=measured_action_bound hT hp hb
    have non:0≤T*κ:=by positivity
    have x: T*m^2/(4*κ) ≤ energy T κ-action T κ m:=by linarith [b.1,show 0≤3*T*m^4/(64*κ^3) by positivity]
    have y:=mul_le_mul_of_nonneg_left x non
    change L≤F κ
    dsimp [F,L,energy]
    simp only [energy] at y
    convert y using 1 <;> field_simp [hp.ne'] <;> ring
  · filter_upwards [eventually_gt_atTop (|m|+1)] with κ H
    have hp:0<κ:=by linarith [abs_nonneg m]
    have hΔ:0<(κ-|m|)*(κ+|m|):=mul_pos (by linarith) (add_pos_of_pos_of_nonneg hp (abs_nonneg m))
    have hb:m^2<κ^2:=by nlinarith only [sq_abs m,hΔ]
    have b:=measured_action_bound hT hp hb
    have x:energy T κ-action T κ m≤T*m^2/(4*κ)+3*T*m^4/(64*κ^3)+T*m^6/(2*κ^5):=by linarith [b.2]
    have y:=mul_le_mul_of_nonneg_left x (show 0≤T*κ by positivity)
    change F κ≤L+_+_
    dsimp [F,L,energy]
    simp only [energy] at y
    convert y using 1 <;> field_simp [hp.ne'] <;> ring

end AdS5CFT4.Perturbative.Pulse
#print axioms AdS5CFT4.Perturbative.Pulse.true_action_period
#print axioms AdS5CFT4.Perturbative.Pulse.elliptic_action
#print axioms AdS5CFT4.Perturbative.Pulse.measured_action_bound
#print axioms AdS5CFT4.Perturbative.Pulse.high_energy_shift
