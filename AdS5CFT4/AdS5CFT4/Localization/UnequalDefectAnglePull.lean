import AdS5CFT4.Localization.UnequalDefectAngleEigen
/-! The literal variable change w↦(w+2+w⁻¹)/4 turns the normalized
SO(3) Legendre polynomial into the degree-2s numerator of the
terminating angular hypergeometric block (5.8). -/
noncomputable section
open Polynomial Finset Real
namespace AdS5CFT4.Localization.UnequalDefect

def xOf(w:ℝ):ℝ := (w+2+w⁻¹)/4

def pull(s:ℕ):ℝ[X] :=
  ∑k∈range (s+1), C ((angGPoly s).coeff k/(4:ℝ)^k)* X^(s-k)*(X+1)^(2*k)

lemma xOf_eq {w:ℝ}(W:w≠0):xOf w=(w+1)^2/(4*w):=by
  unfold xOf;field_simp [W];ring

theorem pull_eval(s:ℕ){w:ℝ}(W:w≠0):
    (pull s).eval w=w^s*(angGPoly s).eval (xOf w):=by
  unfold pull
  rw [eval_finsetSum,eval_eq_sum_range' (show (angGPoly s).natDegree<s+1 from (angG_degree s).trans_lt (Nat.lt_succ_self s)),mul_sum]
  apply sum_congr rfl
  intro k K
  have H:k≤s:=by simpa using Finset.mem_range.mp K
  simp only [eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_one]
  rw [xOf_eq W,div_pow,mul_pow,←pow_mul]
  have E:w^s=w^(s-k)*w^k:=by rw [←pow_add,Nat.sub_add_cancel H]
  rw [E]
  field_simp [pow_ne_zero k W] <;> ring

lemma pull_degree(s:ℕ):(pull s).natDegree≤2*s:=by
  unfold pull
  apply natDegree_sum_le_of_forall_le
  intro k K
  have H:k≤s:=by simpa using Finset.mem_range.mp K
  have A:(X+1:ℝ[X]).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  have B:((X+1:ℝ[X])^(2*k)).natDegree≤2*k:=by
    simpa using natDegree_pow_le_of_le (2*k) A
  calc _≤((C ((angGPoly s).coeff k/(4:ℝ)^k)*X^(s-k)).natDegree)+((X+1:ℝ[X])^(2*k)).natDegree :=natDegree_mul_le
    _≤(s-k)+2*k:=add_le_add ((natDegree_C_mul_le _ _).trans (by simp)) B
    _≤2*s:=by omega

theorem pull_at_zero(s:ℕ):(pull s).eval 0=1:=by
  unfold pull
  rw [eval_finsetSum,sum_eq_single s]
  · simp only [eval_mul,eval_pow,eval_C,eval_X,Nat.sub_self,pow_zero,mul_one,
      eval_add,eval_one,zero_add,one_pow,angG_top]
    exact div_self (by positivity)
  · intro k K N
    have H:k<s:=by have U:=Finset.mem_range.mp K;omega
    simp only [eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_one,zero_add,one_pow,mul_one]
    rw [zero_pow (by omega:s-k≠0),mul_zero]
  · intro H
    exact (H (Finset.mem_range.mpr (Nat.lt_succ_self s))).elim

#print axioms pull_eval
#print axioms pull_degree
#print axioms pull_at_zero
end AdS5CFT4.Localization.UnequalDefect
