import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Explicit algebraic remainder of (1−t)^(-1/2) through quadratic
order on 0≤t≤ 1/4. This is used under the actual noncompact radial
integral, avoiding a formal expansion at fixed ρ and subsequent
unjustified integration. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.InternalCusp

lemma sqrt_bounds_quarter(t:ℝ)(T:0 ≤ t)(U:t ≤ 1/4):
    1/2 ≤ sqrt (1-t) ∧ sqrt (1-t) ≤ 1:=by
  constructor
  · apply (le_sqrt (by norm_num) (by linarith)).2
    linarith
  · exact (sqrt_le_iff).2 ⟨by norm_num,by linarith⟩

theorem binomial_linear(t:ℝ)(T:0 ≤ t)(U:t ≤ 1/4):
    0 ≤ 1/sqrt (1-t)-1-t/2 ∧
      1/sqrt (1-t)-1-t/2 ≤ 3*t^2:=by
  let s:=sqrt (1-t)
  have B:1/2 ≤ s ∧ s ≤ 1:=sqrt_bounds_quarter t T U
  have A:0 < s:=by linarith [B.1]
  have E:s^2=1-t:=sq_sqrt (by linarith)
  have Q:1+s≠0:=by positivity
  have F:1/s-1-t/2=t^2*(s+2)/(2*s*(1+s)^2):=by
    rw [show t=1-s^2 by linarith only [E]]
    field_simp [A.ne',Q]
    ring
  change 0 ≤ 1/s-1-t/2 ∧ 1/s-1-t/2≤ 3*t^2
  rw [F]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    have H:1 ≤ 2*s*(1+s)^2:=by
      have V:1 ≤ 2*s:=by linarith [B.1]
      have W:1 ≤ (1+s)^2:=by nlinarith
      nlinarith only [V,W,mul_nonneg (sub_nonneg.mpr V) (sub_nonneg.mpr W)]
    have C:t^2*(s+2) ≤ 3*t^2:=by
      exact (mul_le_mul_of_nonneg_left (by linarith [B.2] : s+2≤ 3) (sq_nonneg _)).trans_eq (by ring)
    have L:=mul_le_mul_of_nonneg_left H (show 0 ≤ 3*t^2 by positivity)
    linarith only [C,L]

theorem binomial_quadratic(t:ℝ)(T:0 ≤ t)(U:t ≤ 1/4):
    0 ≤ 1/sqrt (1-t)-1-t/2-3*t^2/8 ∧
      1/sqrt (1-t)-1-t/2-3*t^2/8 ≤ 5*t^3:=by
  let s:=sqrt (1-t)
  have B:1/2 ≤ s ∧ s ≤ 1:=sqrt_bounds_quarter t T U
  have A:0 < s:=by linarith [B.1]
  have E:s^2=1-t:=sq_sqrt (by linarith)
  have Q:1+s≠0:=by positivity
  have F:1/s-1-t/2-3*t^2/8=t^3*(3*s^2+9*s+8)/(8*s*(1+s)^3):=by
    rw [show t=1-s^2 by linarith only [E]]
    field_simp [A.ne',Q]
    ring
  change 0 ≤ 1/s-1-t/2-3*t^2/8 ∧ 1/s-1-t/2-3*t^2/8≤ 5*t^3
  rw [F]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    have H:4 ≤ 8*s*(1+s)^3:=by
      have V:4 ≤ 8*s:=by linarith [B.1]
      have W:1 ≤ (1+s)^3:=by nlinarith [pow_nonneg A.le 3]
      have L:=mul_le_mul V W (by norm_num : 0 ≤ (1:ℝ)) (by positivity : 0 ≤ 8*s)
      simpa using L
    have C:s^2≤ 1:=by nlinarith [B.1,B.2]
    have D:3*s^2+9*s+8≤ 20:=by linarith [B.2,C]
    have P:=mul_le_mul_of_nonneg_left D (pow_nonneg T 3)
    have L:=mul_le_mul_of_nonneg_left H (show 0 ≤ 5*t^3 by positivity)
    linarith only [P,L]

#print axioms binomial_linear
#print axioms binomial_quadratic
end AdS5CFT4.Localization.InternalCusp
