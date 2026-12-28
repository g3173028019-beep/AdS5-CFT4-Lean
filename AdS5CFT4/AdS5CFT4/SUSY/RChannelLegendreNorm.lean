import AdS5CFT4.SUSY.RChannelLegendreIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Exact real Legendre norm from the n-fold Rodrigues
integral and the independent Gamma/Beta identity, with
the actual coefficient and factorial normalizations. -/
noncomputable section
open Polynomial MeasureTheory
namespace AdS5CFT4.SUSY.RChannel

theorem leading_derivative(n:ℕ):
 derivative^[n] (realLeg n)=C ((n.factorial:ℝ)*(-1:ℝ)^n*((n+n).choose n:ℝ)):=by
 ext k
 rw [coeff_iterate_derivative,coeff_C]
 cases k with
 | zero=>
   simp only [Nat.zero_add,if_pos rfl,Nat.descFactorial_self,nsmul_eq_mul]
   rw [realLeg,coeff_map,coeff_shiftedLegendre,Nat.choose_self]
   simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
   push_cast
   ring
 | succ k=>
   rw [coeff_eq_zero_of_natDegree_lt (by rw [real_degree];omega)]
   simp

theorem rod_integral(n:ℕ):
 moment (rod n)=((n.factorial:ℝ)^2)/((n+n+1).factorial:ℝ):=by
 have p:0<((n:ℂ)+1).re:=by simp;positivity
 have H:=Complex.betaIntegral_eq_Gamma_mul_div ((n:ℂ)+1) ((n:ℂ)+1) p p
 simp only [Complex.Gamma_nat_eq_factorial] at H
 rw [show ((n:ℂ)+1)+((n:ℂ)+1)=((n+n+1:ℕ):ℂ)+1 by push_cast;ring,
  Complex.Gamma_nat_eq_factorial] at H
 unfold Complex.betaIntegral at H
 simp only [add_sub_cancel_right,Complex.cpow_natCast] at H
 unfold moment rod
 simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_one]
 have K:(∫ x in (0:ℝ)..1,((x:ℂ)^n*(1-(x:ℂ))^n))=
    ((∫ x in (0:ℝ)..1,x^n*(1-x)^n):ℝ):=by
   simp_rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_pow,
     ←Complex.ofReal_mul,intervalIntegral.integral_ofReal]
 rw [K,←pow_two] at H
 apply Complex.ofReal_injective
 push_cast
 exact H

lemma sign_square(n:ℕ):(-1:ℝ)^n*(-1:ℝ)^n=1:=by
 rw [←mul_pow];simp
theorem leg_norm(n:ℕ):gram (realLeg n) (realLeg n)=1/(2*(n:ℝ)+1):=by
 have E:=repeated_parts n n le_rfl (realLeg n)
 rw [rodrigues,gram_constR,leading_derivative] at E
 simp only [gram,eval_C,eval_mul,moment_const,mul_one] at E
 -- repeated_parts has cancelled the factorial and the two signs
 have G:((n.factorial:ℝ))*gram (realLeg n) (realLeg n)=
  (n.factorial:ℝ)*(((n+n).choose n:ℝ)*moment (rod n)):=by
  change (n.factorial:ℝ)*moment (realLeg n*realLeg n)=_ 
  rw [E]
  calc
   _=((n.factorial:ℝ)*((-1:ℝ)^n*(-1:ℝ)^n))*(((n+n).choose n:ℝ)*moment (rod n)):=by ring
   _=_:=by rw [sign_square,mul_one]
 have F:gram (realLeg n) (realLeg n)=((n+n).choose n:ℝ)*moment (rod n):=
  mul_left_cancel₀ (by positivity : (n.factorial:ℝ)≠0) G
 rw [F,rod_integral]
 have H:((n+n).choose n:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ)=((n+n).factorial:ℝ):=by
  exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (n:=n+n) (k:=n) (by omega))
 rw [Nat.factorial_succ,Nat.cast_mul]
 push_cast
 have P:((n+n).factorial:ℝ)≠0:=by positivity
 have Q:((n:ℝ)+n+1)≠0:=by positivity
 field_simp [P,Q]
 nlinarith

theorem leg_exact(n m:ℕ):
 gram (realLeg n) (realLeg m)=if n=m then 1/(2*(n:ℝ)+1) else 0:=by
 by_cases h:n=m
 · subst m;simp [leg_norm]
 · simp [h,leg_orthogonal n m h]
#print axioms leading_derivative
#print axioms rod_integral
#print axioms leg_exact
end AdS5CFT4.SUSY.RChannel
