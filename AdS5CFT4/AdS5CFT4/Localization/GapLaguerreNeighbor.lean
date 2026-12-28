import AdS5CFT4.Localization.GapLaguerreCD
/-! # Neighboring-rank traces from the true Laguerre ODE and discrete shifts -/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank

theorem a_minus(n:ℕ)(u:ℝ):
    a n u=((n:ℝ)*a (n+1) u-u*b (n+1) u)/(n+1:ℝ):=by
  have P:=a_prev n u
  apply (eq_div_iff (by positivity:(n+1:ℝ)≠0)).mpr
  linarith

theorem a_plus(n:ℕ)(u:ℝ):
    a (n+2) u=((n+2+u:ℝ)*a (n+1) u+u*b (n+1) u)/(n+1:ℝ):=by
  have A:=a_step n u
  have B:=a_step (n+1) u
  have C:=l_step n u
  have D:=a_prev n u
  apply (eq_div_iff (by positivity:(n+1:ℝ)≠0)).mpr
  linear_combination (norm:=ring_nf) (n+1:ℝ)*(B-A)+C-D

theorem b_plus(n:ℕ)(u:ℝ):b (n+1) u=b n u+a n u:=by
  unfold b a
  rw [AP_succ,derivative_add,eval_add,LP_derivative]

theorem b_minus(n:ℕ)(u:ℝ):
    b n u=(((n+1+u:ℝ)*b (n+1) u-(n:ℝ)*a (n+1) u))/(n+1:ℝ):=by
  have H:=congrArg Polynomial.derivative (AP_prev n)
  rw [derivative_mul,derivative_X,one_mul,derivative_sub,derivative_mul,derivative_mul,derivative_C,
    derivative_C,zero_mul,zero_add,zero_mul,zero_add] at H
  have E:=congrArg (Polynomial.eval u) H
  simp only [eval_add,eval_mul,eval_X,eval_sub,eval_C] at E
  change b (n+1) u+u*(AP (n+1)).derivative.derivative.eval u=
    (n:ℝ)*b (n+1) u-(n+1:ℝ)*b n u at E
  have O:=b_ode n u
  apply (eq_div_iff (by positivity:(n+1:ℝ)≠0)).mpr
  linear_combination E-O
#print axioms a_plus
#print axioms b_minus
end AdS5CFT4.Localization.GapRank
