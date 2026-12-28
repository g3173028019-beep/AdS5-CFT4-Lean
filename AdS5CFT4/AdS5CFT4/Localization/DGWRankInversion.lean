import AdS5CFT4.Localization.DGWRankPolynomial
/-! # General rank inversion of the literal DGW rational kernel
This is the inversion invariance (1.6) of 2102.09537. Instead of
assuming a functional equation for Q_N, reindex the actual finite
Jacobi sums. The shift-one sum is reciprocal of degree 2N−2; the
shift-two sum has reciprocal complement to shift-one, precisely
because the reflected binomial coefficients obey Pascal. The
removable-pole numerator is consequently anti-reciprocal of degree
2N+1, giving the stated B_N(t)=B_N(1/t)/t for every t>0.
-/
open Polynomial Finset Finset.Nat
noncomputable section
namespace AdS5CFT4.Localization.DGWRankInversion
open DGWRankPolynomial
def aC(n shift j:ℕ):ℝ:=((n+1).choose (n-j):ℝ)*((n-shift).choose j:ℝ)
theorem eval_range(n shift:ℕ)(t:ℝ):
    (jacPoly n shift).eval t=∑j∈range (n+1),aC n shift j*t^(2*j):=by
  unfold jacPoly
  change (evalRingHom t) (∑ij∈antidiagonal n,C (((n+1).choose ij.1*(n-shift).choose ij.2:ℕ):ℝ)*X^(2*ij.2))=_
  rw [map_sum,Finset.Nat.antidiagonal_eq_map,sum_map]
  simp only [Function.Embedding.coeFn_mk,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X,Nat.cast_mul]
  let f:ℕ→ℝ:=fun i ↦((n+1).choose i:ℝ)*((n-shift).choose (n-i):ℝ)*t^(2*(n-i))
  change (∑i∈range (n+1),f i)=_
  rw [←sum_range_reflect f (n+1)]
  apply sum_congr rfl;intro j J
  have H:j≤n:=mem_range_succ_iff.mp J
  unfold f aC
  rw [show n+1-1-j=n-j by omega,show n-(n-j)=j by omega]
theorem eval_short {n shift:ℕ}(N:2≤n)(H:(1:ℕ) ≤ shift)(t:ℝ):
    (jacPoly n shift).eval t=∑j∈range n,aC n shift j*t^(2*j):=by
  rw [eval_range,sum_range_succ]
  have Z:n-shift < n:=by omega
  unfold aC
  rw [Nat.choose_eq_zero_of_lt Z]
  simp
theorem reflect_one {n j:ℕ}(N:2≤n)(J:j < n):
    aC n 1 (n-1-j)=aC n 1 j:=by
  have E:n-(n-1-j)=j+1:=by omega
  have K:((n+1).choose (j+1))=(n+1).choose (n-j):=by
    have A:=Nat.choose_symm (n:=n+1) (k:=j+1) (by omega)
    rw [show n+1-(j+1)=n-j by omega] at A
    exact A.symm
  unfold aC
  rw [E,K,Nat.choose_symm (by omega : j≤n-1)]
theorem reflect_two {n j:ℕ}(N:2≤n)(J:j < n):
    aC n 2 j+aC n 2 (n-1-j)=aC n 1 j:=by
  have E:n-(n-1-j)=j+1:=by omega
  have K:((n+1).choose (j+1))=(n+1).choose (n-j):=by
    have A:=Nat.choose_symm (n:=n+1) (k:=j+1) (by omega)
    rw [show n+1-(j+1)=n-j by omega] at A
    exact A.symm
  have S:(n-2).choose j+(n-2).choose (n-1-j)=(n-1).choose j:=by
    by_cases Z:j=0
    · subst j;rw [Nat.sub_zero,Nat.choose_eq_zero_of_lt (by omega : n-2 < n-1)];simp
    · have J':j-1≤n-2:=by omega
      have A:=Nat.choose_symm (n:=n-2) (k:=j-1) J'
      rw [show n-2-(j-1)=n-1-j by omega] at A
      rw [A]
      have L:(n-1).choose j=(n-2).choose (j-1)+(n-2).choose j:=by
        have A:=Nat.choose_succ_succ (n-2) (j-1)
        rw [show (n-2).succ=n-1 by omega,show (j-1).succ=j by omega] at A
        exact A
      rw [L,add_comm]
  unfold aC
  have S':((n-2).choose j:ℝ)+((n-2).choose (n-1-j):ℝ)=((n-1).choose j:ℝ):=by exact_mod_cast S
  rw [E,K,←mul_add,S']
theorem reflected_eval {n shift:ℕ}(N:2≤n)(H:(1:ℕ) ≤ shift){t:ℝ}(T:0 < t):
    t^(2*(n-1))*(jacPoly n shift).eval (1/t)=∑j∈range n,aC n shift (n-1-j)*t^(2*j):=by
  rw [eval_short N H,mul_sum]
  let f:ℕ→ℝ:=fun j ↦t^(2*(n-1))*(aC n shift j*(1/t)^(2*j))
  change (∑j∈range n,f j)=_
  rw [←sum_range_reflect f n]
  apply sum_congr rfl;intro j J
  have U:j < n:=mem_range.mp J
  unfold f
  rw [show 2*(n-1)=2*j+2*(n-1-j) by omega,pow_add,one_div,inv_pow]
  field_simp [T.ne'] <;>ring
theorem recip_one {n:ℕ}(N:2≤n){t:ℝ}(T:0 < t):
    t^(2*(n-1))*(jacPoly n 1).eval (1/t)=(jacPoly n 1).eval t:=by
  rw [reflected_eval N (by norm_num : (1:ℕ)≤1) T,eval_short N (by norm_num : (1:ℕ)≤1)]
  apply sum_congr rfl;intro j J;rw [reflect_one N (mem_range.mp J)]
theorem recip_two {n:ℕ}(N:2≤n){t:ℝ}(T:0 < t):
    (jacPoly n 2).eval t+t^(2*(n-1))*(jacPoly n 2).eval (1/t)=(jacPoly n 1).eval t:=by
  rw [reflected_eval N (by norm_num : (1:ℕ)≤2) T,eval_short N (by norm_num : (1:ℕ)≤2),eval_short N (by norm_num : (1:ℕ)≤1),←sum_add_distrib]
  apply sum_congr rfl;intro j J
  rw [←add_mul,reflect_two N (mem_range.mp J)]
theorem numerator_recip {n:ℕ}(N:2≤n){t:ℝ}(T:0 < t):
    t^(2*n+1)*(numerator n).eval (1/t)= -(numerator n).eval t:=by
  have Z:t^(2*(n-1))≠0:=pow_ne_zero _ T.ne'
  have A:(jacPoly n 1).eval (1/t)=(jacPoly n 1).eval t/t^(2*(n-1)):=by
    apply (eq_div_iff Z).mpr;rw [mul_comm,recip_one N T]
  have B:(jacPoly n 2).eval (1/t)=((jacPoly n 1).eval t-(jacPoly n 2).eval t)/t^(2*(n-1)):=by
    apply (eq_div_iff Z).mpr
    have E:=recip_two N T;linear_combination E
  have C:t^3*(first n).eval (1/t)=(first n).eval t:=by
    unfold first;simp only [eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_one]
    field_simp [T.ne'] <;>ring
  have D:t^3*(second n).eval (1/t)+(first n).eval t= -(second n).eval t:=by
    unfold first second;simp only [eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C,eval_one]
    field_simp [T.ne'] <;>ring
  unfold numerator
  simp only [eval_add,eval_mul]
  rw [A,B,show 2*n+1=3+2*(n-1) by omega,pow_add]
  calc _=t^3*(first n).eval (1/t)*((jacPoly n 1).eval t-(jacPoly n 2).eval t)+
        t^3*(second n).eval (1/t)*(jacPoly n 1).eval t:=by field_simp [Z] <;>ring
       _=_:=by rw [C,show t^3*(second n).eval (1/t)= -(second n).eval t-(first n).eval t by linarith only [D]];ring
theorem Q_recip {n:ℕ}(N:2≤n){t:ℝ}(T:0 < t):
    (Q n).eval t=t^(2*n)*(Q n).eval (1/t):=by
  by_cases U:t=1
  · subst t;simp
  have F:=congrArg (eval t) (factor N)
  have G:=congrArg (eval (1/t)) (factor N)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at F G
  have E: t^(2*n+1)*((numerator n).eval (1/t))= -(numerator n).eval t:=numerator_recip N T
  have K:(t-1)*(Q n).eval t=(t-1)*(t^(2*n)*(Q n).eval (1/t)):=by
    calc _=((n:ℝ)*(n-1:ℝ)/2)*(numerator n).eval t:=F
         _= -((n:ℝ)*(n-1:ℝ)/2)*(t^(2*n+1)*(numerator n).eval (1/t)):=by rw [E];ring
         _= -(t^(2*n+1))*((1/t-1)*(Q n).eval (1/t)):=by rw [G];ring
         _=_:=by rw [pow_succ];field_simp [T.ne'] <;>ring
  exact mul_left_cancel₀ (sub_ne_zero.mpr U) K
theorem inversion {n:ℕ}(N:2≤n){t:ℝ}(T:0 < t):B n t=B n (1/t)/t:=by
  unfold B
  rw [Q_recip N T,show 1+1/t=(1+t)/t by field_simp [T.ne'] <;>ring,div_pow,pow_succ t]
  field_simp [T.ne',show 1+t≠0 by positivity] <;>ring
#print axioms reflect_two
#print axioms numerator_recip
#print axioms inversion
end AdS5CFT4.Localization.DGWRankInversion
