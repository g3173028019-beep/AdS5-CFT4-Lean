import AdS5CFT4.Perturbative.TwistTwoOPELegendreMoment
/-! Reconstruct the actual monomial from the genuine Legendre
moments, not an assumed infinite Legendre expansion. A polynomial
of degree d has nonzero moment against P_d by exact leading
derivative and Rodrigues; this proves finite expansion uniqueness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Polynomial MeasureTheory Finset AdS5CFT4.SUSY.RChannel

theorem actual_top_derivative(p:ℝ[X]):
    derivative^[p.natDegree] p=C ((p.natDegree.factorial:ℝ)*p.leadingCoeff):=by
  ext k
  rw [coeff_iterate_derivative,coeff_C]
  cases k with
  | zero=>
    simp only [Nat.zero_add,ite_true,Nat.descFactorial_self,nsmul_eq_mul,coeff_natDegree]
  | succ k=>
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem gram_top_nonzero(p:ℝ[X])(hp:p≠0):
    gram p (realLeg p.natDegree)≠0:=by
  have H:=repeated_parts p.natDegree p.natDegree le_rfl p
  rw [rodrigues,gram_constR,actual_top_derivative,
    show C ((p.natDegree.factorial:ℝ)*p.leadingCoeff)=
      C ((p.natDegree.factorial:ℝ)*p.leadingCoeff)*1 by rw [mul_one],gram_constL] at H
  have R:gram 1 (rod p.natDegree)=moment (rod p.natDegree):=by simp [gram]
  rw [R,rod_integral] at H
  intro Z
  rw [Z,mul_zero] at H
  have L:p.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hp
  have A:(-1:ℝ)^p.natDegree≠0:=pow_ne_zero _ (by norm_num)
  have B:(p.natDegree.factorial:ℝ)≠0:=by positivity
  have C:((p.natDegree.factorial:ℝ)^2)/((p.natDegree+p.natDegree+1).factorial:ℝ)≠0:=by positivity
  exact (mul_ne_zero A (mul_ne_zero (mul_ne_zero B L) C)) H.symm

theorem gram_add_left(p q r:ℝ[X]):gram (p+q) r=gram p r+gram q r:=by
  unfold gram moment
  rw [add_mul]
  simp only [eval_add]
  exact intervalIntegral.integral_add ((p*r).continuous.intervalIntegrable _ _)
    ((q*r).continuous.intervalIntegrable _ _)
theorem gram_sub_left(p q r:ℝ[X]):gram (p-q) r=gram p r-gram q r:=by
  unfold gram moment
  rw [sub_mul]
  simp only [eval_sub]
  exact intervalIntegral.integral_sub ((p*r).continuous.intervalIntegrable _ _)
    ((q*r).continuous.intervalIntegrable _ _)
theorem gram_sum_left{α:Type*}(s:Finset α)(f:α→ℝ[X])(q:ℝ[X]):
    gram (∑ i∈s,f i) q=∑ i∈s,gram (f i) q:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [gram_zeroL]
  | insert a s ha ih=>rw [sum_insert ha,gram_add_left,ih,sum_insert ha]

def signedExpansion(m:ℕ):ℝ[X]:=
  ∑ j∈range (m+1),C ((-1:ℝ)^j*legWeight m j)*realLeg j

theorem expansion_gram(m j:ℕ)(h:j≤m):
    gram (signedExpansion m) (realLeg j)=gram (X^m) (realLeg j):=by
  unfold signedExpansion
  rw [gram_sum_left]
  simp only [gram_constL,leg_exact,mul_ite,mul_zero]
  rw [sum_ite_eq']
  simp only [mem_range,show j<m+1 by omega,ite_true]
  have E:=monomial_coeff m j h
  have H:(2*(j:ℝ)+1)≠0:=by positivity
  field_simp [H]
  linear_combination -E

theorem expansion_degree(m:ℕ):(signedExpansion m).natDegree≤m:=by
  unfold signedExpansion
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply le_trans natDegree_mul_le
  rw [natDegree_C,zero_add,real_degree]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem actual_monomial_expansion(m:ℕ):(X:ℝ[X])^m=signedExpansion m:=by
  let p:ℝ[X]:=X^m-signedExpansion m
  have h:p.natDegree≤m:=by
    unfold p
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (expansion_degree m))
  by_contra H
  have Q:p≠0:=by unfold p;exact sub_ne_zero.mpr H
  have G:=gram_top_nonzero p Q
  have Z:gram p (realLeg p.natDegree)=0:=by
    unfold p at ⊢
    rw [gram_sub_left,expansion_gram m _ h,sub_self]
  exact G Z

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.gram_top_nonzero
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_monomial_expansion
