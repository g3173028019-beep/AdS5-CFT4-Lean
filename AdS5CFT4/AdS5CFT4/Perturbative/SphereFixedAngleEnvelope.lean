import AdS5CFT4.Perturbative.SphereFixedAngleReflection
import AdS5CFT4.Perturbative.SphereFixedAngleLaplace

/-! The real physical fixed-angle amplitude has the Gross–Mende
exponential envelope on any high-energy filter uniformly away from
all three actual sine zeros. This is an upper AND lower bound, not a
claim of monotone decay through the actual poles. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FixedAngle
open Real Set Filter
open scoped Topology

def oscillLog(α β s:ℝ):ℝ:=
  log |sin (π*(α*s))|+log |sin (π*(β*s))|-log |sin (π*s)|

theorem oscillLog_bounded {α β s d:ℝ}(hd:0<d)(H:safeAngles α β s d):
    -(3*|log d|)≤oscillLog α β s ∧ oscillLog α β s≤3*|log d|:=by
  have A:=Real.log_le_log hd H.1
  have B:=Real.log_le_log hd H.2.1
  have C:=Real.log_le_log hd H.2.2
  have a:=Real.log_nonpos (abs_nonneg (sin (π*s))) (abs_sin_le_one _)
  have b:=Real.log_nonpos (abs_nonneg (sin (π*(α*s)))) (abs_sin_le_one _)
  have c:=Real.log_nonpos (abs_nonneg (sin (π*(β*s)))) (abs_sin_le_one _)
  have l:log d≤0:=A.trans a
  rw [abs_of_nonpos l]
  unfold oscillLog
  constructor <;>linarith

theorem oscillLog_ratio {ι:Type*}{l:Filter ι}{S:ι→ℝ}{α β d:ℝ}(hd:0<d)
    (L:Tendsto S l atTop)(H:∀ᶠ i in l,safeAngles α β (S i) d):
    Tendsto (fun i=>oscillLog α β (S i)/S i) l (𝓝 0):=by
  let K:=3*|log d|
  have U:Tendsto (fun i=>K/S i) l (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp L).const_mul K
  have D:Tendsto (fun i=>-K/S i) l (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp L).const_mul (-K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' D U
  · filter_upwards [H,L.eventually_gt_atTop 0] with i hi hp
    exact (div_le_div_iff_of_pos_right hp).2 (oscillLog_bounded hd hi).1
  · filter_upwards [H,L.eventually_gt_atTop 0] with i hi hp
    exact (div_le_div_iff_of_pos_right hp).2 (oscillLog_bounded hd hi).2

theorem log_amplitude_envelope {ι:Type*}{l:Filter ι}{S:ι→ℝ}{α β d:ℝ}
    (ha:0<α)(hb:0<β)(hab:α+β=1)(hd:0<d)
    (L:Tendsto S l atTop)(H:∀ᶠ i in l,safeAngles α β (S i) d):
    Tendsto (fun i=>log |physicalAmplitude α β (S i)|/S i) l (𝓝 (2*entropyRate α β)):=by
  have A:=((beta_log_rate ha hb hab).comp L).const_mul 2
  have B:=oscillLog_ratio hd L H
  have C:Tendsto (fun i=>log π/S i) l (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp L).const_mul (log π)
  have D:Tendsto (fun s:ℝ=>log s/s) atTop (𝓝 0):=by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have T:=((A.add B).sub C).sub ((D.comp L).const_mul 2)
  apply (show Tendsto (fun i=>2*(log (betaMass α β (S i))/S i)+
      oscillLog α β (S i)/S i-log π/S i-2*(log (S i)/S i)) l
      (𝓝 (2*entropyRate α β)) from by simpa using T).congr'
  filter_upwards [H,L.eventually_gt_atTop 0] with i hi hp
  rcases safe_sine_nonzero hd hi with ⟨a,b,c⟩
  rw [exact_amplitude_log ha hb hab hp a b c]
  unfold oscillLog
  ring

/-- Actual exponential two-sided bounds on the safe physical sheet. -/
theorem amplitude_two_sided {ι:Type*}{l:Filter ι}{S:ι→ℝ}{α β d ε:ℝ}
    (ha:0<α)(hb:0<β)(hab:α+β=1)(hd:0<d)(he:0<ε)
    (L:Tendsto S l atTop)(H:∀ᶠ i in l,safeAngles α β (S i) d):
    ∀ᶠ i in l,exp ((2*entropyRate α β-ε)*S i) < |physicalAmplitude α β (S i)| ∧
      |physicalAmplitude α β (S i)| < exp ((2*entropyRate α β+ε)*S i):=by
  have T:=tendsto_order.1 (log_amplitude_envelope ha hb hab hd L H)
  filter_upwards [H,L.eventually_gt_atTop 0,T.1 _ (show 2*entropyRate α β-ε<2*entropyRate α β by linarith),
    T.2 _ (show 2*entropyRate α β<2*entropyRate α β+ε by linarith)] with i hi hp hl hu
  have nz:=abs_pos.mpr (physical_nonzero ha hb hab hp hd hi)
  constructor
  · rw [←exp_log nz,exp_lt_exp]
    exact (lt_div_iff₀ hp).1 hl
  · rw [←exp_log nz,exp_lt_exp]
    exact (div_lt_iff₀ hp).1 hu

#print axioms oscillLog_ratio
#print axioms log_amplitude_envelope
#print axioms amplitude_two_sided
end AdS5CFT4.Perturbative.FixedAngle
