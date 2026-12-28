import AdS5CFT4.Localization.GapBorelKernel
/-! # Genuine polynomial numerator of the arbitrary Gaussian IBP recursion
The rational kernel has exact denominator (1+t)^{m+1+h},
a factor t^b and a polynomial of degree at most h. This gives
an explicit independent finite recurrence for its numerator,
with no assumption about any proposed Jacobi identity.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.GapBorel

def num:ℕ→ℕ→ℕ→ℝ[X]
|0,_,_=>1
|h+1,n,m=>C ((h:ℝ)+n+1/2)*(X+1)*num h n m-
      C (m+1:ℝ)*X*num h (n+1) (m+1)

theorem num_degree(h n m:ℕ):(num h n m).natDegree ≤ h:=by
  induction h generalizing n m with
  | zero=>simp [num]
  | succ h ih=>
    rw [num]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have A:(C ((h:ℝ)+n+1/2)*(X+1):ℝ[X]).natDegree ≤ 1:=
        (natDegree_C_mul_le _ _).trans (by compute_degree)
      have B:=ih n m
      omega
    · apply natDegree_mul_le.trans
      have A:(C (m+1:ℝ)*X:ℝ[X]).natDegree ≤ 1:=
        (natDegree_C_mul_le _ _).trans (by simp)
      have B:=ih (n+1) (m+1)
      omega

theorem num_exact(h n m:ℕ){t:ℝ}(T:0 ≤ t):
    K h n m t=t^n*(num h n m).eval t/(1+t)^(m+1+h):=by
  induction h generalizing n m with
  | zero=>simp [K,num]
  | succ h ih=>
    rw [K,num,ih n m,ih (n+1) (m+1)]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_X]
    have A:m+1+(h+1)=m+1+h+1:=by omega
    have B:m+1+1+h=m+1+h+1:=by omega
    rw [A,B,pow_succ (1+t),pow_succ t]
    field_simp [show 1+t≠0 by positivity] <;>ring
#print axioms num_exact
#print axioms num_degree
end AdS5CFT4.Localization.GapBorel
