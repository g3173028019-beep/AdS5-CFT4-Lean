import Mathlib
import Mathlib.Data.Nat.Choose.Vandermonde
/-! # General finite-rank DGW kernel numerator: actual removable pole
2102.09537 Eqs.1.4,1.5 give Q_N in terms of Jacobi polynomials
P_N^{(1,-2)}, P_N^{(1,-1)} at (1+t²)/(1−t²). We retain the exact
finite binomial antidiagonal sum defining these Jacobi polynomials.
After substitution the expression becomes a polynomial numerator
divided by (t−1). Vandermonde proves that division is exact, so
the actual polynomial defined by monic division is valid also at
t=1, has degree at most 2N−1, and vanishes at the origin.
The physical identification of its general-rank lattice lift with
the localized integrated correlator is the cited conjectural input,
not a theorem supplied by the polynomial identities.
-/
open Polynomial Finset Finset.Nat
noncomputable section
namespace AdS5CFT4.Localization.DGWRankPolynomial
def jacPoly(n shift:ℕ):ℝ[X]:=
  ∑ij∈antidiagonal n,C (((n+1).choose ij.1*(n-shift).choose ij.2:ℕ):ℝ)*X^(2*ij.2)
theorem at_one(n shift:ℕ):(jacPoly n shift).eval 1=(((n+1)+(n-shift)).choose n:ℝ):=by
  unfold jacPoly
  change evalRingHom 1 (∑ij∈antidiagonal n,C (((n+1).choose ij.1*(n-shift).choose ij.2:ℕ):ℝ)*X^(2*ij.2))=_
  rw [map_sum]
  simp only [map_mul,map_pow,coe_evalRingHom,eval_C,eval_X,one_pow,mul_one]
  exact_mod_cast (Nat.add_choose_eq (n+1) (n-shift) n).symm
theorem at_zero(n shift:ℕ):(jacPoly n shift).eval 0=((n+1).choose n:ℝ):=by
  unfold jacPoly
  change evalRingHom 0 (∑ij∈antidiagonal n,C (((n+1).choose ij.1*(n-shift).choose ij.2:ℕ):ℝ)*X^(2*ij.2))=_
  rw [map_sum,sum_eq_single (n,0)]
  · simp
  · intro ij J K
    have H:ij.2≠0:=by
      intro E
      rcases ij with ⟨i,j⟩
      have J':i+j=n:=Finset.HasAntidiagonal.mem_antidiagonal.mp J
      apply K
      have E':j=0:=E
      have K':i=n:=by omega
      simp [E',K']
    have Z:2*ij.2≠0:=by omega
    simp [zero_pow Z]
  · simp
theorem jac_degree(n shift:ℕ):(jacPoly n shift).natDegree≤2*(n-shift):=by
  unfold jacPoly
  apply natDegree_sum_le_of_forall_le
  intro ij _
  by_cases H:ij.2≤n-shift
  · calc _≤(C (((n+1).choose ij.1*(n-shift).choose ij.2:ℕ):ℝ):ℝ[X]).natDegree+(X^(2*ij.2):ℝ[X]).natDegree:=natDegree_mul_le
         _=2*ij.2:=by rw [natDegree_C,natDegree_X_pow,zero_add]
         _≤_:=by omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-shift < ij.2)]
    simp
theorem central_pair {n:ℕ}(H:2≤n):
    (((n+1)+(n-1)).choose n:ℝ)=2*(((n+1)+(n-2)).choose n:ℝ):=by
  have E:(n+1)+(n-1)=2*n:=by omega
  have F:(n+1)+(n-2)=2*n-1:=by omega
  rw [E,F]
  have X:n=(n-1)+1:=by omega
  have Y:2*n=(2*n-1)+1:=by omega
  have T: (2*n-1).choose (n-1)=(2*n-1).choose n:=by
    have L:=Nat.choose_symm (n:=2*n-1) (k:=n) (by omega)
    rw [show 2*n-1-n=n-1 by omega] at L
    exact L
  have W:(2*n).choose n=(2*n-1).choose (n-1)+(2*n-1).choose n:=by
    rw [Y,X,Nat.choose_succ_succ]
    congr 1 <;>omega
  rw [W,T]
  push_cast;ring
def first(n:ℕ):ℝ[X]:=(X+1)*(C 3+C (8*(n:ℝ)-6)*X+C 3*X^2)
def second(n:ℕ):ℝ[X]:=C 3*X^2-C (8*(n:ℝ))*X-C 3
def numerator(n:ℕ):ℝ[X]:=first n*jacPoly n 2+second n*jacPoly n 1
theorem numerator_zero(n:ℕ):(numerator n).eval 0=0:=by
  simp [numerator,first,second,at_zero] <;>ring
theorem numerator_one {n:ℕ}(H:2≤n):(numerator n).eval 1=0:=by
  simp only [numerator,first,second,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,one_pow,mul_one,at_one]
  rw [central_pair H]
  ring
theorem first_degree(n:ℕ):(first n).natDegree≤3:=by unfold first;compute_degree
theorem second_degree(n:ℕ):(second n).natDegree≤2:=by unfold second;compute_degree
theorem numerator_degree {n:ℕ}(H:2≤n):(numerator n).natDegree≤2*n:=by
  unfold numerator
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by have A:=first_degree n;have B:=jac_degree n 2;omega)
  · exact natDegree_mul_le.trans (by have A:=second_degree n;have B:=jac_degree n 1;omega)
def Q(n:ℕ):ℝ[X]:=C ((n:ℝ)*(n-1:ℝ)/2)*(numerator n /ₘ (X-C 1))
theorem factor {n:ℕ}(H:2≤n):
    (X-C 1)*Q n=C ((n:ℝ)*(n-1:ℝ)/2)*numerator n:=by
  have E:=modByMonic_add_div (numerator n) (X-C (1:ℝ))
  rw [modByMonic_X_sub_C_eq_C_eval,numerator_one H,C_0,zero_add] at E
  unfold Q
  rw [mul_left_comm,E]
theorem Q_at_zero {n:ℕ}(H:2≤n):(Q n).eval 0=0:=by
  have E:=congrArg (eval (0:ℝ)) (factor H)
  simp only [eval_mul,eval_sub,eval_X,eval_C,numerator_zero,mul_zero,zero_sub] at E
  linarith
theorem Q_degree {n:ℕ}(H:2≤n):(Q n).natDegree≤2*n-1:=by
  unfold Q
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_divByMonic _ (monic_X_sub_C 1),natDegree_X_sub_C]
  exact Nat.sub_le_sub_right (numerator_degree H) 1
def B(n:ℕ)(t:ℝ):ℝ:=(Q n).eval t/(1+t)^(2*n+1)
theorem original_expression {n:ℕ}(H:2≤n){t:ℝ}(T:t≠1):
    (Q n).eval t=((n:ℝ)*(n-1:ℝ)/2)*
      ((1+t)*(3+(8*(n:ℝ)+3*t-6)*t)*(jacPoly n 2).eval t+
      (3*t^2-8*(n:ℝ)*t-3)*(jacPoly n 1).eval t)/(t-1):=by
  have E:=congrArg (eval t) (factor H)
  simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_C,eval_one,numerator,first,second] at E
  apply (eq_div_iff (sub_ne_zero.mpr T)).mpr
  calc _=(t-1)*(Q n).eval t:=by ring
       _=_:=by rw [E];ring
#print axioms at_one
#print axioms numerator_one
#print axioms Q_degree
#print axioms original_expression
end AdS5CFT4.Localization.DGWRankPolynomial
