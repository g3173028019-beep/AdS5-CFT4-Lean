import AdS5CFT4.Gauge.JanusAxionAction
import AdS5CFT4.Moduli.D3Newton
/-! Absolute tree-level axion stiffness from independent D3 flux and
ten-dimensional Einstein–Hilbert reduction. The IIB axion action
with e^{2φ}(∂C0)^2 uses exactly the same Newton coefficient since
the uplift has round S5 and fixed dilaton along its angles.
Physical source θ=2π C0 is fixed separately. Contrast the c=0
round-AdS limit, computed directly rather than dividing by c.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusAxion
open AdS5CFT4.Protected.DilatonJanus AdS5CFT4.Moduli Real Set MeasureTheory
open scoped Topology Interval
theorem actual_quantized_action(B:Branch)(p0 θl θr:ℝ)(hc:B.c≠0)
    {gs α G10 G5 r:ℝ}(hg:0<gs)(hα:0<α)(h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 (1^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:EHZeroModeMatches 1 G10 G5):
    thetaAction B p0 (1/(16*π*G5)) θl θr=(N:ℝ)^2*(θr-θl)^2/
      (64*π^4*resistance B p0):=by
  have h:=D3_five_newton_factor hg hα (by norm_num:0<(1:ℝ)) h10 h5 hr N quantized iib reduced
  norm_num at h
  have K:1/(16*π*G5)=(N:ℝ)^2/(8*π^2):=by
    field_simp [h5.ne',pi_pos.ne'] at h ⊢
    linear_combination 2*h
  rw [K,actual_theta_action B p0 _ θl θr hc]
  ring

theorem round_data(B:Branch)(hc:B.c=0):
    B.y0=1 ∧ B.radius=1 ∧ (∀x,B.Q x=1) ∧ (∀x,B.scalar x=0):=by
  have h:=B.charge
  rw [hc,zero_pow (by decide:2≠0),zero_div,rootParam] at h
  have E:B.y0=1:=by
    have H:= (div_eq_zero_iff.mp h.symm).resolve_right (pow_ne_zero _ B.y0_pos.ne')
    linarith
  refine ⟨E,?_,?_,?_⟩
  · simp [Branch.radius,E]
  · intro x
    simp [Branch.Q,quotient,E,rootParam]
  · intro x
    unfold Branch.scalar Branch.scalarSlope
    simp [hc]
theorem round_resistance(B:Branch)(p0:ℝ)(hc:B.c=0):
    resistance B p0=(4/3)*exp (-2*p0):=by
  obtain ⟨h0,hR,hQ,hP⟩:=round_data B hc
  have e:(resistanceWeight B p0)=(fun x=>(1-x^2)*exp (-2*p0)):=by
    funext x;unfold resistanceWeight phi Branch.y;rw [h0,hQ,hP,sqrt_one,div_one,add_zero]
  rw [resistance,e,hR]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const,integral_pow]
    norm_num
  · exact intervalIntegrable_const
  · exact (continuous_pow 2).intervalIntegrable _ _
#print axioms actual_quantized_action
#print axioms round_resistance
end AdS5CFT4.Gauge.JanusAxion
