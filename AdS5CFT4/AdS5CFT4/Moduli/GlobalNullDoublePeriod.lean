import AdS5CFT4.Moduli.GlobalNullDoublePhysical
import AdS5CFT4.Moduli.LLMAngularIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Exact recurrence of the actual doubly rotating null geodesic:
over one radial period π/J in its affine parameter, integrated global
time, AdS S³ angular position, and S⁵ great-circle angle each advance
by π. The true inverse-cosine period integral (already proved
independently from Fourier/Poisson angular calculus) is reused with
the actual change of variable 2Js. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalNull
open Real MeasureTheory Filter Set Causal
open scoped Interval Topology

def Orbit.period(O:Orbit):ℝ:=π/O.j

theorem Orbit.period_pos(O:Orbit):0<O.period:=div_pos pi_pos O.jp

theorem Orbit.phase_shift(O:Orbit)(s:ℝ):
    2*O.j*(s+O.period)=2*O.j*s+2*π:=by
  unfold Orbit.period;field_simp [O.jp.ne'] <;>ring

theorem Orbit.y_periodic(O:Orbit):Function.Periodic O.y O.period:=by
  intro s
  unfold Orbit.y
  rw [O.phase_shift,cos_add_two_pi]

theorem Orbit.dy_periodic(O:Orbit):Function.Periodic O.dy O.period:=by
  intro s
  unfold Orbit.dy
  rw [O.phase_shift,sin_add_two_pi]

theorem Orbit.dt_periodic(O:Orbit):Function.Periodic O.dt O.period:=by
  intro s;unfold Orbit.dt;rw [O.y_periodic s]

theorem Orbit.dφ_periodic(O:Orbit):Function.Periodic O.dφ O.period:=by
  intro s;unfold Orbit.dφ;rw [O.y_periodic s]

/-- Independent angular integration for either radial-clock denominator
c or 1+c. It gives the exact affine-time integral, not an assumed
periodicity of the corresponding coordinate. -/
theorem Orbit.period_integral(O:Orbit){C P:ℝ}(hC:O.a<C)(Pp:0<P)
    (E:P^2=C^2-O.a^2):
    (∫ s in (0:ℝ)..O.period,(C-O.a*cos (2*O.j*s))⁻¹)=π/(O.j*P):=by
  have H:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=O.period)
    (fun θ:ℝ ↦ (LLM.denAngle C O.a θ)⁻¹) (mul_ne_zero (by norm_num : (2:ℝ)≠0) O.jp.ne')
  have F:2*O.j*O.period=2*π:=by
    unfold Orbit.period;field_simp [O.jp.ne'] <;>ring
  simp only [mul_zero,F,smul_eq_mul] at H
  change (∫ s in (0:ℝ)..O.period,(C-O.a*cos (2*O.j*s))⁻¹)=_ at H
  rw [H,LLM.inv_angular O.ap.le hC Pp E]
  ring

theorem Orbit.time_period(O:Orbit):
    O.time O.period=π:=by
  unfold Orbit.time Orbit.dt Orbit.y
  have A:O.a<1+O.c:=by linarith [O.ac]
  have P:=sqrt_pos.2 O.time_gap
  have E:sqrt ((1+O.c)^2-O.a^2)^2=(1+O.c)^2-O.a^2:=sq_sqrt O.time_gap.le
  rw [show (fun t:ℝ ↦ O.E/(1+(O.c-O.a*cos (2*O.j*t)))) =
       (fun t ↦ O.E*(1+O.c-O.a*cos (2*O.j*t))⁻¹) by funext t;ring,
      intervalIntegral.integral_const_mul,O.period_integral A P E,Orbit.E]
  field_simp [O.jp.ne',P.ne']

theorem Orbit.angle3_period(O:Orbit):
    O.angle3 O.period=π:=by
  unfold Orbit.angle3 Orbit.dφ Orbit.y
  have P:=sqrt_pos.2 O.radial_gap
  have E:sqrt (O.c^2-O.a^2)^2=O.c^2-O.a^2:=sq_sqrt O.radial_gap.le
  rw [show (fun t:ℝ ↦ O.J3/(O.c-O.a*cos (2*O.j*t))) =
      (fun t ↦ O.J3*(O.c-O.a*cos (2*O.j*t))⁻¹) by funext t;ring,
    intervalIntegral.integral_const_mul,O.period_integral O.ac P E,Orbit.J3]
  field_simp [O.jp.ne',P.ne']

theorem Orbit.angle5_period(O:Orbit):
    O.angle5 O.period=π:=by unfold Orbit.angle5 Orbit.period;field_simp [O.jp.ne']

theorem Orbit.every_period (O:Orbit)(s:ℝ):
    O.y (s+O.period)=O.y s ∧ O.dy (s+O.period)=O.dy s ∧
    O.time (s+O.period)=O.time s+π ∧ O.angle3 (s+O.period)=O.angle3 s+π ∧
    O.angle5 (s+O.period)=O.angle5 s+π:=by
  refine ⟨O.y_periodic s,O.dy_periodic s,?_,?_,?_⟩
  · have H:=O.dt_periodic.intervalIntegral_add_eq_add 0 s (fun a b ↦ O.dt_cont.intervalIntegrable a b)
    simp only [zero_add] at H
    change O.time (s+O.period)=O.time s+O.time O.period at H
    rwa [O.time_period] at H
  · have H:=O.dφ_periodic.intervalIntegral_add_eq_add 0 s (fun a b ↦ O.dφ_cont.intervalIntegrable a b)
    simp only [zero_add] at H
    change O.angle3 (s+O.period)=O.angle3 s+O.angle3 O.period at H
    rwa [O.angle3_period] at H
  · unfold Orbit.angle5
    rw [mul_add,show O.j*O.period=π from O.angle5_period]

theorem Orbit.actual_s3_antipode(O:Orbit)(s:ℝ):
    circle3 (O.angle3 (s+O.period))= -(circle3 (O.angle3 s)):=by
  rw [(O.every_period s).2.2.2.1]
  funext i;fin_cases i <;>simp [circle3,Real.cos_add_pi,Real.sin_add_pi,Pi.neg_apply]

theorem Orbit.actual_s5_antipode(B:OrthoPair)(O:Orbit)(s:ℝ):
    (greatCircle B O.j (s+O.period)).val= -((greatCircle B O.j s).val):=by
  change B.combine (cos (O.j*(s+O.period))) (sin (O.j*(s+O.period)))=_
  have E:O.j*(s+O.period)=O.j*s+π:=by
    rw [mul_add,show O.j*O.period=π from O.angle5_period]
  rw [E,Real.cos_add_pi,Real.sin_add_pi]
  change B.combine (-cos (O.j*s)) (-sin (O.j*s))=
    -(B.combine (cos (O.j*s)) (sin (O.j*s)))
  unfold OrthoPair.combine
  simp [neg_smul,add_comm]

#print axioms Orbit.time_period
#print axioms Orbit.every_period
#print axioms Orbit.actual_s3_antipode
#print axioms Orbit.actual_s5_antipode
end AdS5CFT4.Moduli.GlobalNull
