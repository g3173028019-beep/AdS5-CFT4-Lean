import AdS5CFT4.Gauge.GaugeDressingLine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A true finite-thickness electric flux smearing supported near an
intermediate radial surface. The canonical electric momentum smear
P[J] translates A_z by J, so its actual Poisson action on the radial
Wilson dressing is proved by the functional jet, not a singular
equal-point delta. A continuous triangular pulse of unit line
integral gives exactly −iq times the dressed field when the surface
crosses the open radial line, and zero if disjoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open Real Complex MeasureTheory Set
open scoped Interval

def pulse (c d s:ℝ):ℝ:=max 0 (1-|s-c|/d)/d

theorem pulse_continuous (c d:ℝ):Continuous (pulse c d):=by
  unfold pulse
  fun_prop

theorem pulse_left_zero {c d s:ℝ}(hd:0<d)(h:s≤c-d):pulse c d s=0:=by
  have E:s-c≤0:=by linarith
  unfold pulse
  rw [abs_of_nonpos E,max_eq_left (by
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hd).2
    linarith)]
  simp

theorem pulse_right_zero {c d s:ℝ}(hd:0<d)(h:c+d≤s):pulse c d s=0:=by
  have E:0≤s-c:=by linarith
  unfold pulse
  rw [abs_of_nonneg E,max_eq_left (by
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hd).2
    linarith)]
  simp

theorem pulse_left {c d s:ℝ}(hd:0<d)(h:c-d≤s)(h':s≤c):
    pulse c d s=(s-c+d)/d^2:=by
  have E:s-c≤0:=by linarith
  unfold pulse
  rw [abs_of_nonpos E,max_eq_right (by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).2
    linarith)]
  field_simp [hd.ne']
  ring

theorem pulse_right {c d s:ℝ}(hd:0<d)(h:c≤s)(h':s≤c+d):
    pulse c d s=(c+d-s)/d^2:=by
  have E:0≤s-c:=by linarith
  unfold pulse
  rw [abs_of_nonneg E,max_eq_right (by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).2
    linarith)]
  field_simp [hd.ne']
  ring

theorem pulse_half_integral {c d:ℝ}(hd:0<d):
    line (c-d) c (pulse c d)=1/2 ∧ line c (c+d) (pulse c d)=1/2:=by
  constructor
  · have E:line (c-d) c (pulse c d)=∫s in c-d..c,(s-c+d)/d^2:=by
      unfold line
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith: c-d≤c)] at hs
      exact pulse_left hd hs.1 hs.2
    rw [E]
    have J(s:ℝ)(hs:s∈[[c-d,c]]):HasDerivAt (fun x:ℝ=>(x-c+d)^2/(2*d^2))
        ((s-c+d)/d^2) s:=by
      apply (((((hasDerivAt_id' s).sub_const c).add_const d).pow 2).div_const _).congr_deriv
      field_simp [hd.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt J (by apply Continuous.intervalIntegrable;fun_prop)]
    field_simp [hd.ne']
    ring
  · have E:line c (c+d) (pulse c d)=∫s in c..c+d,(c+d-s)/d^2:=by
      unfold line
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith: c≤c+d)] at hs
      exact pulse_right hd hs.1 hs.2
    rw [E]
    have J(s:ℝ)(hs:s∈[[c,c+d]]):HasDerivAt (fun x:ℝ=> -(c+d-x)^2/(2*d^2))
        ((c+d-s)/d^2) s:=by
      apply (((((hasDerivAt_id' s).const_sub (c+d)).pow 2).neg).div_const _).congr_deriv
      field_simp [hd.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt J (by apply Continuous.intervalIntegrable;fun_prop)]
    field_simp [hd.ne']
    ring

theorem pulse_disjoint_left {b z c d:ℝ}(hd:0<d)(hb:b≤z)(hz:z≤c-d):
    line b z (pulse c d)=0:=by
  unfold line
  calc
    _=∫s in b..z,(0:ℝ):=by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hb] at hs
      exact pulse_left_zero hd (hs.2.trans hz)
    _=0:=by simp

theorem pulse_disjoint_right {b z c d:ℝ}(hd:0<d)(hb:b≤z)(hz:c+d≤b):
    line b z (pulse c d)=0:=by
  unfold line
  calc
    _=∫s in b..z,(0:ℝ):=by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hb] at hs
      exact pulse_right_zero hd (hz.trans hs.1)
    _=0:=by simp

theorem pulse_full_integral {b z c d:ℝ}(hd:0<d)(hb:b≤c-d)(hz:c+d≤z):
    line b z (pulse c d)=1:=by
  have C (a b:ℝ):IntervalIntegrable (pulse c d) MeasureTheory.volume a b:=
    (pulse_continuous c d).intervalIntegrable _ _
  have adj (a b t:ℝ):line a b (pulse c d)+line b t (pulse c d)=line a t (pulse c d):=
    intervalIntegral.integral_add_adjacent_intervals (C a b) (C b t)
  have H:=pulse_half_integral (c:=c) hd
  rw [←adj b (c-d) z,←adj (c-d) c z,←adj c (c+d) z,H.1,H.2,
      pulse_disjoint_left hd hb le_rfl,pulse_disjoint_right hd hz le_rfl]
  ring

theorem actual_crossing_flux {q b z c d:ℝ}{A:ℝ→ℝ}
    (hA:IntervalIntegrable A MeasureTheory.volume b z)(ψ:ℂ)
    (hd:0<d)(hb:b≤c-d)(hz:c+d≤z):
    HasDerivAt (fun ε:ℝ=>dressed q b z (fun s=>A s+ε*pulse c d s) ψ)
      (-I*(q:ℝ)*dressed q b z A ψ) 0:=by
  have H:=actual_electric_smear_bracket hA ((pulse_continuous c d).intervalIntegrable b z) ψ (q:=q)
  rw [pulse_full_integral hd hb hz,mul_one] at H
  exact H

#print axioms pulse_full_integral
#print axioms actual_crossing_flux
end AdS5CFT4.Gauge.Dressing
