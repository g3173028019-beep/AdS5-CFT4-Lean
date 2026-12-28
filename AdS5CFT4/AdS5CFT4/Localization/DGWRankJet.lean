import AdS5CFT4.Localization.DGWRankPolynomial
/-! # Actual first two weak coefficients of the general rank kernel
Compute the genuine coefficient jets of the finite Jacobi antidiagonal
sums at the regular origin, then use exact division by X−1 and the
ordinary derivative of the rational B_N(t). There is no finite-rank
fit or guessed extension from N=2. The degree-independent rational
jet operation is also useful for the rank Laplace recurrence.
-/
open Polynomial Finset Finset.Nat Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankJet
open DGWRankPolynomial
theorem jac_coeff1(n shift:ℕ):(jacPoly n shift).coeff 1=0:=by
  unfold jacPoly
  rw [←lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply]
  apply sum_eq_zero;intro ij _
  rw [coeff_C_mul_X_pow,if_neg (by omega : 1≠2*ij.2)]
theorem jac_coeff2 {n:ℕ}(H:2≤n)(shift:ℕ):
    (jacPoly n shift).coeff 2=((n+1).choose 2:ℝ)*((n-shift:ℕ):ℝ):=by
  unfold jacPoly
  rw [←lcoeff_apply,map_sum]
  simp_rw [lcoeff_apply]
  rw [sum_eq_single (n-1,1)]
  · rw [coeff_C_mul_X_pow]
    norm_num only [mul_one,ite_true,Nat.choose_one_right]
    have E:=Nat.choose_symm (n:=n+1) (k:=2) (by omega)
    rw [show n+1-2=n-1 by omega] at E
    rw [E]
    push_cast;ring
  · intro ij I J
    have Z:ij.2≠1:=by
      intro E
      have T:=Finset.HasAntidiagonal.mem_antidiagonal.mp I
      apply J
      apply Prod.ext <;>omega
    rw [coeff_C_mul_X_pow,if_neg (by omega : 2≠2*ij.2)]
  · intro K;exfalso
    apply K
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
theorem cast_choose_two(n:ℕ):((n+1).choose 2:ℝ)=(n:ℝ)*(n+1)/2:=by
  have H:=Nat.two_mul_choose_two (n+1)
  have E:2*((n+1).choose 2:ℝ)=((n:ℝ)+1)*(n:ℝ):=by exact_mod_cast (show 2*((n+1).choose 2)=(n+1)*n by simpa using H)
  linarith
theorem jac_d1(n shift:ℕ):(jacPoly n shift).derivative.eval 0=0:=by
  rw [←coeff_zero_eq_eval_zero,coeff_derivative,jac_coeff1];simp
theorem jac_d2 {n:ℕ}(H:2≤n)(shift:ℕ):
    (jacPoly n shift).derivative.derivative.eval 0=(n:ℝ)*(n+1)*((n-shift:ℕ):ℝ):=by
  rw [←coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative,jac_coeff2 H,cast_choose_two]
  norm_num;ring
theorem num_d1(n:ℕ):
    (numerator n).derivative.eval 0= -3*((n:ℝ)+1):=by
  simp [numerator,first,second,derivative_mul,at_zero,jac_d1,Nat.choose_succ_self_right]
  ring
theorem num_d2 {n:ℕ}(H:2≤n):
    (numerator n).derivative.derivative.eval 0=13*(n:ℝ)*((n:ℝ)+1):=by
  simp [numerator,first,second,derivative_mul,at_zero,jac_d1,jac_d2 H,Nat.choose_succ_self_right,
    Nat.cast_sub (show 1≤n by omega),Nat.cast_sub H]
  ring
theorem Q_d1 {n:ℕ}(H:2≤n):
    (Q n).derivative.eval 0=(3/2)*(n:ℝ)*((n:ℝ)^2-1):=by
  have E:=congrArg (fun p:ℝ[X] ↦p.derivative.eval 0) (factor H)
  simp [derivative_mul,Q_at_zero H,num_d1] at E
  rw [E];ring
theorem Q_d2 {n:ℕ}(H:2≤n):
    (Q n).derivative.derivative.eval 0=(3-13/2*(n:ℝ))*(n:ℝ)*((n:ℝ)^2-1):=by
  have E:=congrArg (fun p:ℝ[X] ↦p.derivative.derivative.eval 0) (factor H)
  simp [derivative_mul,Q_at_zero H,Q_d1 H,num_d2 H] at E
  linear_combination -E
def rat(p:ℝ[X])(d:ℕ)(t:ℝ):ℝ:=p.eval t/(1+t)^d
def jet(p:ℝ[X])(d:ℕ):ℝ[X]:=(1+X)*p.derivative-C (d:ℝ)*p
theorem rat_D(p:ℝ[X])(d:ℕ){t:ℝ}(T:1+t≠0):
    HasDerivAt (rat p d) (rat (jet p d) (d+1) t) t:=by
  have P:HasDerivAt (fun u:ℝ ↦1+u) 1 t:=by simpa [add_comm] using (hasDerivAt_id t).const_add 1
  have J:HasDerivAt (fun x:ℝ ↦x^(-(d:ℤ))) ((-(d:ℤ):ℝ)*(1+t)^(-(d:ℤ)-1)) (1+t):=
    hasDerivAt_zpow _ _ (Or.inl T)
  have E:=J.comp t P
  have I:-(d:ℤ)-1= -((d+1:ℕ):ℤ):=by omega
  rw [I] at E
  have A:HasDerivAt (fun u:ℝ ↦(1+u) ^ (-(d:ℤ))) (-(d:ℝ)*((1+t)^(d+1))⁻¹) t:=by
    simpa only [Function.comp_def,Int.cast_neg,Int.cast_natCast,mul_one,zpow_neg,zpow_natCast] using E
  convert (p.hasDerivAt t).mul A using 1
  · funext u;unfold rat;simp [Pi.mul_apply,zpow_neg,zpow_natCast,div_eq_mul_inv]
  · unfold rat jet;simp [eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C]
    rw [pow_succ]
    field_simp [T] <;>ring
theorem rat_d0(p:ℝ[X])(d:ℕ):deriv (rat p d) 0=p.derivative.eval 0-(d:ℝ)*p.eval 0:=by
  rw [(rat_D p d (t:=0) (by norm_num)).deriv]
  simp [rat,jet]
theorem rat_d2_0(p:ℝ[X])(d:ℕ):
    deriv (deriv (rat p d)) 0= p.derivative.derivative.eval 0-
      2*(d:ℝ)*p.derivative.eval 0+(d:ℝ)*(d+1:ℝ)*p.eval 0:=by
  have H:deriv (rat p d)=ᶠ[𝓝 (0:ℝ)] rat (jet p d) (d+1):=by
    filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t T
    exact (rat_D p d (show 1+t≠0 by have T':-1 < t:=T;linarith)).deriv
  rw [H.deriv_eq,rat_d0]
  simp [jet,derivative_mul,Nat.cast_add,Nat.cast_one]
  ring
theorem B_d1 {n:ℕ}(H:2≤n):deriv (B n) 0=(3/2)*(n:ℝ)*((n:ℝ)^2-1):=by
  change deriv (rat (Q n) (2*n+1)) 0=_
  rw [rat_d0,Q_at_zero H,Q_d1 H];ring
theorem B_d2 {n:ℕ}(H:2≤n):
    deriv (deriv (B n)) 0= -(25/2)*(n:ℝ)^2*((n:ℝ)^2-1):=by
  change deriv (deriv (rat (Q n) (2*n+1))) 0=_
  rw [rat_d2_0,Q_at_zero H,Q_d1 H,Q_d2 H]
  push_cast;ring
#print axioms Q_d1
#print axioms Q_d2
#print axioms B_d1
#print axioms B_d2
end AdS5CFT4.Localization.DGWRankJet
