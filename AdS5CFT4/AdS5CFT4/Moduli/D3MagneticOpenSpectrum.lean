import AdS5CFT4.Moduli.D3MagneticOpenMode

/-! Exact nonzero circular-mode frequency characteristic. Relative
magnetic angle is the actual T-dual endpoint orientation, including
large same-plane fields, and the sign flips under conjugation.
No integer moding is postulated at differing boundaries. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real

def characteristic(b0 b1 ω:ℝ):ℝ:=
    (b0-b1)*cos (ω*π)-(1+b0*b1)*sin (ω*π)

theorem second_boundary {ω a:ℝ}(wn:ω≠0)(an:a≠0)(b0 b1:ℝ):
    boundaryPair b1 ω a (b0*a) π↔characteristic b0 b1 ω=0:=by
  rw [actual_mode_boundary]
  unfold profile profileD characteristic
  have E:ω*(-a*sin (ω*π)+b0*a*cos (ω*π))-b1*ω*(a*cos (ω*π)+b0*a*sin (ω*π))=
      ω*a*((b0-b1)*cos (ω*π)-(1+b0*b1)*sin (ω*π)):=by ring
  rw [E,mul_eq_zero,or_iff_right (mul_ne_zero wn an)]

theorem cos_relative(b0 b1:ℝ):
    cos (relativeAngle b0 b1)=(1+b0*b1)/(sqrt (1+b0^2)*sqrt (1+b1^2)):=by
  unfold relativeAngle magneticAngle
  rw [cos_sub,cos_arctan,cos_arctan,sin_arctan,sin_arctan]
  field_simp [show sqrt (1+b0^2)≠0 by positivity,show sqrt (1+b1^2)≠0 by positivity] <;>ring

theorem sin_relative(b0 b1:ℝ):
    sin (relativeAngle b0 b1)=(b0-b1)/(sqrt (1+b0^2)*sqrt (1+b1^2)):=by
  unfold relativeAngle magneticAngle
  rw [sin_sub,cos_arctan,cos_arctan,sin_arctan,sin_arctan]
  field_simp [show sqrt (1+b0^2)≠0 by positivity,show sqrt (1+b1^2)≠0 by positivity] <;>ring

theorem true_characteristic_angle(b0 b1 ω:ℝ):
    sin (π*ω-relativeAngle b0 b1)= -characteristic b0 b1 ω/(sqrt (1+b0^2)*sqrt (1+b1^2)):=by
  rw [sin_sub,cos_relative,sin_relative]
  unfold characteristic
  rw [show π*ω=ω*π by ring]
  ring

theorem fractional_frequency(b0 b1 ω:ℝ):
    characteristic b0 b1 ω=0 ↔ ∃n:ℤ,ω=(n:ℝ)+relativeAngle b0 b1/π:=by
  have P:0<sqrt (1+b0^2)*sqrt (1+b1^2):=by positivity
  constructor
  · intro H
    have E:sin (π*ω-relativeAngle b0 b1)=0:=by
      rw [true_characteristic_angle,H,neg_zero,zero_div]
    obtain ⟨n,hn⟩:=sin_eq_zero_iff.mp E
    refine ⟨n,?_⟩
    apply mul_left_cancel₀ pi_ne_zero
    field_simp [pi_ne_zero]
    linarith [hn]
  · rintro ⟨n,hn⟩
    have E:sin (π*ω-relativeAngle b0 b1)=0:=sin_eq_zero_iff.mpr ⟨n,by
      rw [hn];field_simp [pi_ne_zero];ring⟩
    rw [true_characteristic_angle,div_eq_zero_iff,or_iff_left P.ne',neg_eq_zero] at E
    exact E

theorem actual_nonzero_mode_iff {ω a:ℝ}(wn:ω≠0)(an:a≠0)(b0 b1 b:ℝ):
    leftRight b0 b1 ω a b↔ b=b0*a ∧ ∃n:ℤ,ω=(n:ℝ)+relativeAngle b0 b1/π:=by
  unfold leftRight
  rw [first_boundary wn]
  constructor
  · rintro ⟨E,H⟩
    rw [E,second_boundary wn an,fractional_frequency] at H
    exact ⟨E,H⟩
  · rintro ⟨E,H⟩
    refine ⟨E,?_⟩
    rw [E,second_boundary wn an,fractional_frequency]
    exact H

theorem conjugate_angle(b0 b1:ℝ):relativeAngle (-b0) (-b1)= -relativeAngle b0 b1:=by
  unfold relativeAngle magneticAngle
  rw [arctan_neg,arctan_neg]
  ring

def twist(b0 b1:ℝ):ℝ:=|relativeAngle b0 b1|/π
theorem twist_range(b0 b1:ℝ):0≤twist b0 b1 ∧ twist b0 b1<1:=by
  unfold twist
  exact ⟨div_nonneg (abs_nonneg _) pi_pos.le,(div_lt_one pi_pos).mpr (relative_angle_range b0 b1)⟩

#print axioms fractional_frequency
#print axioms actual_nonzero_mode_iff
#print axioms twist_range
end AdS5CFT4.Moduli.OpenMagnetic
