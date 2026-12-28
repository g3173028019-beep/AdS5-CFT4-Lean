import AdS5CFT4.Localization.GapBorelRationalNumerator
import AdS5CFT4.Localization.GapBorelGapDegree
/-! # Same exact rational polynomial class at every finite rank
For rank N=n+2, the directly generated B^gap has the exact common
denominator (1+t)^{2N+1}, numerator degree ≤ 2N−1 and zero constant.
These are real algebraic consequences of the original finite
Hermite pair measure and actual Gaussian recurrence. The remaining
all-rank Jacobi comparison is a finite polynomial identity, not
proved by merely showing these common degree/denominator bounds.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapBorel
open JointHermite

def maxH(n:ℕ):ℕ:=2*n+1

theorem gap_degree_bound(n:ℕ):(gapPolynomial (n+2)).natDegree ≤ 2*maxH n:=by
  have H:=gap_degree (N:=n+2) (by omega)
  unfold maxH
  omega

theorem c_zero(n h:ℕ)(H:(gapPolynomial (n+2)).natDegree<2*h):c n h=0:=by
  unfold c
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt H,zero_mul]

theorem generated_restrict(n:ℕ)(t:ℝ):
    generatedB n t=3/2*∑h∈range (maxH n+1),c n h*D h t:=by
  unfold generatedB indices
  congr 1
  let b:ℕ:=(gapPolynomial (n+2)).natDegree
  change (∑h∈range (b+1),c n h*D h t)=∑h∈range (maxH n+1),c n h*D h t
  by_cases E:b ≤ maxH n
  · apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro h H O
    have L:b+1 ≤ h:=by simpa [Finset.mem_range,not_lt] using O
    rw [c_zero n h (by change b<2*h;omega),zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro h H O
    have L:maxH n+1 ≤ h:=by simpa [Finset.mem_range,not_lt] using O
    have U:=gap_degree_bound n
    rw [c_zero n h (by omega),zero_mul]

def qterm(n h:ℕ):ℝ[X]:=
    (X*num h 1 3-X^2*num h 2 3)*(X+1)^(maxH n-h)

def Qgap(n:ℕ):ℝ[X]:=
    C (3/2)*∑h∈range (maxH n+1),C (c n h)*qterm n h

theorem qterm_degree(n h:ℕ)(H:h ≤ maxH n):
    (qterm n h).natDegree ≤ maxH n+2:=by
  unfold qterm
  apply natDegree_mul_le.trans
  have A:(X*num h 1 3-X^2*num h 2 3:ℝ[X]).natDegree ≤ h+2:=by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have B:=num_degree h 1 3
      rw [natDegree_X];omega
    · apply natDegree_mul_le.trans
      have B:=num_degree h 2 3
      rw [natDegree_X_pow];omega
  have B:((X+1)^(maxH n-h):ℝ[X]).natDegree ≤ maxH n-h:=by
    apply natDegree_pow_le.trans
    have C:(X+1:ℝ[X]).natDegree ≤ 1:=by compute_degree
    exact (Nat.mul_le_mul_left _ C).trans_eq (by simp)
  omega

theorem Qgap_degree(n:ℕ):(Qgap n).natDegree ≤ 2*(n+2)-1:=by
  unfold Qgap
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro h H
  apply (natDegree_C_mul_le _ _).trans
  have L:h ≤ maxH n:=by have:=mem_range.mp H;omega
  have E:=qterm_degree n h L
  unfold maxH at E
  omega

theorem Qgap_zero(n:ℕ):(Qgap n).eval 0=0:=by
  unfold Qgap
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum]
  simp [qterm]

theorem qterm_exact(n h:ℕ)(H:h ≤ maxH n){t:ℝ}(T:0 ≤ t):
    (qterm n h).eval t/(1+t)^(maxH n+4)=D h t:=by
  unfold qterm D
  rw [num_exact h 1 3 T,num_exact h 2 3 T]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_one,pow_one]
  have E:maxH n+4=(maxH n-h)+(4+h):=by omega
  rw [E,pow_add]
  field_simp [show 1+t≠0 by positivity] <;>ring

theorem generated_rational(n:ℕ){t:ℝ}(T:0 ≤ t):
    generatedB n t=(Qgap n).eval t/(1+t)^(2*(n+2)+1):=by
  rw [generated_restrict,Qgap,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum,
    mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro h H
  have L:h ≤ maxH n:=by have:=mem_range.mp H;omega
  have E:2*(n+2)+1=maxH n+4:=by unfold maxH;omega
  rw [Polynomial.eval_mul,Polynomial.eval_C,mul_div_assoc,E,qterm_exact n h L T]
#print axioms Qgap_degree
#print axioms Qgap_zero
#print axioms generated_rational
end AdS5CFT4.Localization.GapBorel
