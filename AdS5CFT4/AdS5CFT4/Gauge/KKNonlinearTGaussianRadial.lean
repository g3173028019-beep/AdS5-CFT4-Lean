import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic
/-! Actual positive six-dimensional Gaussian radial measure
and its quadratic moment. The angular measure disintegration
uses r^5 dr. The exact integrals are derived using Gamma. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Real Set MeasureTheory
theorem actual_radial_mass {b:ℝ}(hb:0<b):
    (∫r in Ioi (0:ℝ),r^5*exp (-b*r^2))=b⁻¹^3:=by
  have A:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=5) (b:=b) (by norm_num) (by norm_num) hb
  have G:Gamma 3=2:=by simpa using Gamma_nat_eq_factorial 2
  rw [show (-(5+1:ℝ)/2) = -(3:ℝ) by norm_num,show ((5+1:ℝ)/2)=3 by norm_num,G,
    rpow_neg hb.le] at A
  simpa [Real.rpow_natCast,div_eq_mul_inv] using A

theorem actual_radial_second {b:ℝ}(hb:0<b):
    (∫r in Ioi (0:ℝ),r^7*exp (-b*r^2))=3*b⁻¹^4:=by
  have A:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=7) (b:=b) (by norm_num) (by norm_num) hb
  have G:Gamma 4=6:=by norm_num [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial,Nat.factorial]
  rw [show (-(7+1:ℝ)/2) = -(4:ℝ) by norm_num,show ((7+1:ℝ)/2)=4 by norm_num,G,
    rpow_neg hb.le] at A
  have E:(∫r in Ioi (0:ℝ),r^7*exp (-b*r^2))=(b^4)⁻¹*(1/2)*6:=by
    simpa [Real.rpow_natCast] using A
  rw [E]
  ring
#print axioms actual_radial_mass
#print axioms actual_radial_second
end AdS5CFT4.Gauge.KKNonAbelian
