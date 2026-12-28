import AdS5CFT4.Moduli.SphereFourierSaddle
import AdS5CFT4.Moduli.SphereDeterminantAction
import AdS5CFT4.Moduli.D3PhaseBoundary
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Weak singlet holonomy transition and strong Hawking–Page crossing are
different numbers on *the same* boundary S³ of radius L. No interpolation
in the 't Hooft coupling is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open Filter

def letterFugacity (L β : ℝ) := Real.exp (-β/(2*L))
def criticalBeta (L : ℝ) := L*Real.log (7+4*Real.sqrt 3)
def weakTemperature (L : ℝ) := (criticalBeta L)⁻¹

theorem critical_fugacity {L : ℝ} (hL : 0<L) : letterFugacity L (criticalBeta L)=yH := by
  have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  have p : 0<2+Real.sqrt 3 := by positivity
  have e : 7+4*Real.sqrt 3=(2+Real.sqrt 3)^2 := by nlinarith
  rw [letterFugacity,criticalBeta,e,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [show -(L*((2:ℝ)*Real.log (2+Real.sqrt 3)))/(2*L)= -Real.log (2+Real.sqrt 3) by field_simp]
  rw [Real.exp_neg,Real.exp_log p]
  have hh : (2+Real.sqrt 3)*(2-Real.sqrt 3)=1 := by nlinarith
  unfold yH; field_simp; linarith

theorem unique_weak_threshold {L β : ℝ} (hL : 0<L) (hβ : 0<β) :
    modeCost (letterFugacity L β) 1=0 ↔ β=criticalBeta L := by
  have hp : 0<letterFugacity L β := Real.exp_pos _
  have h1 : letterFugacity L β<1 := by unfold letterFugacity; apply Real.exp_lt_one_iff.mpr; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (by positivity)
  rw [first_winding,(hagedorn_sign hp.le h1).2.1,←critical_fugacity hL]
  unfold letterFugacity
  rw [Real.exp_eq_exp]
  constructor
  · intro h; field_simp [hL.ne'] at h; linarith
  · rintro rfl; rfl

private theorem temperature_gap : 2*Real.pi<3*Real.log (7+4*Real.sqrt 3) := by
  have hs : 3/2<(Real.sqrt (3:ℝ)) := by nlinarith [Real.sq_sqrt (by norm_num : 0≤(3:ℝ)),Real.sqrt_nonneg 3]
  have v : (13:ℝ)<7+4*Real.sqrt 3 := by linarith
  have he : Real.exp (2*Real.pi)<Real.exp 7 := Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_d2])
  have e7 : Real.exp (7:ℝ)=(Real.exp 1)^7 := by norm_num [←Real.exp_nat_mul]
  have q1 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 7≠0)
  have q2 := pow_lt_pow_left₀ v (by norm_num) (by decide : 3≠0)
  have e3 : Real.exp (3*Real.log (7+4*Real.sqrt 3))=(7+4*Real.sqrt 3)^3 := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  apply Real.exp_lt_exp.mp
  rw [e3]
  rw [e7] at he
  exact he.trans (q1.trans ((by norm_num : (3:ℝ)^7<13^3).trans q2))

theorem weak_below_strong {L : ℝ} (hL : 0<L) :
    0<weakTemperature L ∧ weakTemperature L < Global.temperature L L := by
  have lp : 0<Real.log (7+4*Real.sqrt 3) := Real.log_pos (by linarith [Real.sqrt_nonneg 3])
  have h := temperature_gap
  rw [(Global.branch_temperatures hL hL).2.mpr (Or.inl rfl)]
  unfold weakTemperature criticalBeta
  constructor
  · positivity
  · rw [inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h hL]

#print axioms unique_weak_threshold
#print axioms weak_below_strong
end AdS5CFT4.Moduli.Letters
