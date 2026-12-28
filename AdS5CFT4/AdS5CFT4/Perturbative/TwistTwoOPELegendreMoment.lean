import AdS5CFT4.SUSY.RChannelLegendreNorm
/-! Exact original real shifted-Legendre moments of a monomial:
Rodrigues, repeated true integration by parts and beta measure.
These will be the hypergeometric collinear block weights for the
physical one-loop leading-twist OPE. No OPE spectrum assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Polynomial MeasureTheory AdS5CFT4.SUSY.RChannel

def legWeight(m j:ℕ):ℝ:=
  (2*(j:ℝ)+1)*(m.factorial:ℝ)^2/
    (((m-j).factorial:ℝ)*((m+j+1).factorial:ℝ))

theorem monomial_beta(m j:ℕ):
    moment ((X:ℝ[X])^m*(1-X)^j)=
      (m.factorial:ℝ)*(j.factorial:ℝ)/((m+j+1).factorial:ℝ):=by
  have p:0<((m:ℂ)+1).re:=by simp;positivity
  have q:0<((j:ℂ)+1).re:=by simp;positivity
  have H:=Complex.betaIntegral_eq_Gamma_mul_div ((m:ℂ)+1) ((j:ℂ)+1) p q
  simp only [Complex.Gamma_nat_eq_factorial] at H
  rw [show ((m:ℂ)+1)+((j:ℂ)+1)=((m+j+1:ℕ):ℂ)+1 by push_cast;ring,
    Complex.Gamma_nat_eq_factorial] at H
  unfold Complex.betaIntegral at H
  simp only [add_sub_cancel_right,Complex.cpow_natCast] at H
  unfold moment
  simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_one]
  have K:(∫ x in (0:ℝ)..1,((x:ℂ)^m*(1-(x:ℂ))^j))=
      ((∫ x in (0:ℝ)..1,x^m*(1-x)^j):ℝ):=by
    simp_rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_pow,←Complex.ofReal_mul,intervalIntegral.integral_ofReal]
  rw [K] at H
  apply Complex.ofReal_injective
  push_cast
  exact H

theorem actual_monomial_gram(m j:ℕ)(h:j≤m):
    gram (X^m) (realLeg j)=
      (-1:ℝ)^j*(m.factorial:ℝ)^2/
        (((m-j).factorial:ℝ)*((m+j+1).factorial:ℝ)):=by
  have E:=repeated_parts j j le_rfl (X^m:ℝ[X])
  rw [rodrigues,gram_constR,iterate_derivative_X_pow_eq_C_mul,gram_constL] at E
  have A:gram (X^(m-j)) (rod j)=moment (X^m*(1-X)^j):=by
    unfold gram rod
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h]
  rw [A,monomial_beta] at E
  have F:((m-j).factorial:ℝ)*(m.descFactorial j:ℝ)=(m.factorial:ℝ):=by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  have A0:((m-j).factorial:ℝ)≠0:=by positivity
  have B0:((m+j+1).factorial:ℝ)≠0:=by positivity
  have C0:(j.factorial:ℝ)≠0:=by positivity
  apply (eq_div_iff (mul_ne_zero A0 B0)).2
  field_simp [B0] at E
  linear_combination (m-j).factorial*E+
    (-1:ℝ)^j*(m.factorial:ℝ)*F

theorem monomial_coeff(m j:ℕ)(h:j≤m):
    (2*(j:ℝ)+1)*gram (X^m) (realLeg j)=(-1:ℝ)^j*legWeight m j:=by
  rw [actual_monomial_gram m j h]
  unfold legWeight
  ring

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_monomial_gram
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.monomial_coeff
