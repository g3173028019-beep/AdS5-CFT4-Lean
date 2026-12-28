import AdS5CFT4.Localization.JacobiRankCertificate
/-! # Actual vanishing of the coefficient of the Euler total derivative
The finite certificate at rank N=m+4 implies that the precise (N+1)st
coefficient of P^m residual vanishes, independent of any analytic jet
or all-rank matching assumption.
-/
noncomputable section
open Polynomial
namespace AdS5CFT4.Localization.JacobiRank

theorem residual_total(m:ℕ)(t:ℝ):
    (P t)^m*resid (m+4:ℝ) t=
      X*((P t)^(m+1)*U (m+4:ℝ) t).derivative-
        C (m+5:ℝ)*((P t)^(m+1)*U (m+4:ℝ) t):=by
  rw [certificate]
  simp only [derivative_mul,derivative_pow,Nat.add_sub_cancel,mul_add,mul_sub]
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow,pow_succ,eval_natCast,Nat.cast_add,Nat.cast_one]
  ring

theorem residual_zero(m:ℕ)(t:ℝ):((P t)^m*resid (m+4:ℝ) t).coeff (m+5)=0:=by
  rw [residual_total,coeff_sub,show m+5=(m+4)+1 by omega,coeff_X_mul,coeff_derivative,coeff_C_mul]
  push_cast
  ring
#print axioms residual_zero
end AdS5CFT4.Localization.JacobiRank
