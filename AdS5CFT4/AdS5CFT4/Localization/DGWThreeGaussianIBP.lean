import Mathlib
/-! # Genuine repeated Gaussian rational integration by parts
For every positive Z and nonnegative integer n,m, the
untruncated Gaussian rational moments satisfy the exact recurrence
 Z I(n+2,m+1)=(n+1)/2 I(n,m+1)−(m+1)I(n+2,m+2).
The original real derivative and both infinite endpoint limits
are verified, with actual L¹ bounds. Polynomial numerators need
not be bounded; their Gaussian envelope controls the tails.
-/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWThreeIBP
def den(r:ℝ):ℝ:=1+r^2
def e(Z r:ℝ):ℝ:=exp (-Z*r^2)
def w(Z:ℝ)(n m:ℕ)(r:ℝ):ℝ:=e Z r*r^n/(den r)^m
def I(Z:ℝ)(n m:ℕ):ℝ:=∫r:ℝ,w Z n m r
theorem den_pos(r:ℝ):0 < den r:=by unfold den;positivity
theorem den_ge(r:ℝ):1≤den r:=by unfold den;linarith [sq_nonneg r]
theorem norm_bound(Z:ℝ)(n m:ℕ)(r:ℝ):
    ‖w Z n m r‖≤|r|^n*e Z r:=by
  have E:0<e Z r:=exp_pos _
  rw [w,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos E,abs_pow,abs_of_pos (pow_pos (den_pos r) _)]
  apply (div_le_self (by positivity) _).trans_eq (mul_comm _ _)
  exact one_le_pow₀ (den_ge r)
theorem integrable_w{Z:ℝ}(H:0 < Z)(n m:ℕ):Integrable (w Z n m):=by
  have A:=integrable_rpow_mul_exp_neg_mul_sq (b:=Z) H
    (s:=(n:ℝ)) (by linarith [show 0≤(n:ℝ) by positivity])
  simp only [Real.rpow_natCast] at A
  have C:Continuous (fun r:ℝ↦e Z r*r^n):=by unfold e;fun_prop
  have D:Continuous (fun r:ℝ↦den r^m):=by unfold den;fun_prop
  apply A.norm.mono' ((C.div₀ D (fun r↦pow_ne_zero _ (den_pos r).ne')).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun r↦by
    simp only [norm_mul,Real.norm_eq_abs,abs_pow,abs_of_pos (exp_pos _)]
    exact norm_bound Z n m r)
theorem tail_w{Z:ℝ}(H:0 < Z)(n m:ℕ):Tendsto (w Z n m) (cocompact ℝ) (𝓝 0):=by
  have A:=tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact H (n:ℝ)
  simp only [Real.rpow_natCast] at A
  exact squeeze_zero_norm' (Filter.Eventually.of_forall (norm_bound Z n m)) A
theorem actual_derivative(Z:ℝ)(n m:ℕ)(r:ℝ):
    HasDerivAt (w Z (n+1) (m+1))
      ((n+1:ℝ)*w Z n (m+1) r-2*(m+1:ℝ)*w Z (n+2) (m+2) r-2*Z*w Z (n+2) (m+1) r) r:=by
  have P:HasDerivAt den (2*r) r:=by
    change HasDerivAt (fun x:ℝ↦1+x^2) (2*r) r
    exact ((hasDerivAt_id' r).pow 2).const_add 1 |>.congr_deriv (by simp)
  have Q:HasDerivAt (e Z) (-2*Z*r*e Z r) r:=by
    apply (((hasDerivAt_id' r).pow 2).const_mul (-Z)).exp.congr_deriv
    unfold e
    simp
    ring
  have R:HasDerivAt (fun x:ℝ↦x^(n+1)) ((n+1:ℝ)*r^n) r:=by
    simpa [Nat.cast_add,Pi.pow_apply] using (hasDerivAt_pow (n+1) r)
  apply ((Q.fun_mul R).fun_div (P.pow (m+1)) (pow_ne_zero _ (den_pos r).ne')).congr_deriv
  unfold w
  simp only [Nat.add_sub_cancel,Nat.cast_succ,Pi.pow_apply,Pi.div_apply]
  simp only [pow_succ]
  field_simp [(den_pos r).ne',pow_ne_zero _ (den_pos r).ne']
  ring

theorem recurrence{Z:ℝ}(H:0 < Z)(n m:ℕ):
    Z*I Z (n+2) (m+1)=((n+1:ℝ)/2)*I Z n (m+1)-(m+1:ℝ)*I Z (n+2) (m+2):=by
  have A:Integrable (fun r↦(n+1:ℝ)*w Z n (m+1) r):=(integrable_w H _ _).const_mul _
  have B:Integrable (fun r↦2*(m+1:ℝ)*w Z (n+2) (m+2) r):=(integrable_w H _ _).const_mul _
  have C:Integrable (fun r↦2*Z*w Z (n+2) (m+1) r):=(integrable_w H _ _).const_mul _
  have J:=integral_of_hasDerivAt_of_tendsto (actual_derivative Z n m)
    ((A.sub B).sub C) ((tail_w H _ _).mono_left atBot_le_cocompact)
    ((tail_w H _ _).mono_left atTop_le_cocompact)
  have K:=integral_sub' (A.sub B) C
  change (∫r,(n+1:ℝ)*w Z n (m+1) r-2*(m+1:ℝ)*w Z (n+2) (m+2) r-2*Z*w Z (n+2) (m+1) r)=_ at K
  rw [K] at J
  simp only [Pi.sub_apply] at J
  have L:=integral_sub' A B
  change (∫r,(n+1:ℝ)*w Z n (m+1) r-2*(m+1:ℝ)*w Z (n+2) (m+2) r)=_ at L
  rw [L,integral_const_mul,integral_const_mul,integral_const_mul,sub_self] at J
  unfold I
  linarith only [J]
#print axioms integrable_w
#print axioms actual_derivative
#print axioms recurrence
end AdS5CFT4.Localization.DGWThreeIBP
