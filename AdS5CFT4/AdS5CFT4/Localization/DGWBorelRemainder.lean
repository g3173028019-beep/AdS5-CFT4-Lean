import AdS5CFT4.Localization.DGWBorelTaylor
/-! Genuine rational extraction of every Taylor remainder, valid on the
whole positive integration domain rather than only inside the convergent
Borel disk. The numerator degree remains bounded uniformly in order. -/
noncomputable section
open Polynomial Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankPolynomial

def denom(n:ℕ):ℝ[X]:=(1+X)^(2*n+1)
def peel(n:ℕ):ℕ→ℝ[X]
|0=>Q n
|k+1=>(peel n k-C ((peel n k).eval 0)*denom n) /ₘ X
def extract(n k:ℕ):ℝ:=(peel n k).eval 0
def rem(n k:ℕ)(t:ℝ):ℝ:=(peel n k).eval t/(1+t)^(2*n+1)

theorem peel_factor(n k:ℕ):
    X*peel n (k+1)=peel n k-C (extract n k)*denom n:=by
  let P:=peel n k-C (extract n k)*denom n
  have E:P.eval 0=0:=by simp [P,extract,denom]
  have H:=modByMonic_add_div P (X-C (0:ℝ))
  rw [modByMonic_X_sub_C_eq_C_eval,E,C_0,zero_add,sub_zero] at H
  simpa only [peel,P,extract] using H

theorem peel_deg {n:ℕ}(N:2≤n)(k:ℕ):(peel n k).natDegree≤2*n+1:=by
  induction k with
  |zero=>have H:=Q_degree N;simp [peel];omega
  |succ k ih=>
    rw [peel,natDegree_divByMonic _ monic_X,natDegree_X]
    have A:(denom n).natDegree≤2*n+1:=by
      unfold denom
      simpa using (natDegree_pow_le_of_le (p:=(1+X:ℝ[X])) (m:=1) (2*n+1) (by compute_degree))
    have B:=natDegree_C_mul_le ((peel n k).eval 0) (denom n)
    have D:=natDegree_sub_le (peel n k) (C ((peel n k).eval 0)*denom n)
    omega

theorem rem_zero(n k:ℕ):rem n k 0=extract n k:=by simp [rem,extract]
theorem rem_cont(n k:ℕ):ContinuousAt (rem n k) 0:=by unfold rem;fun_prop (disch:=norm_num)
theorem rem_measurable(n k:ℕ):Measurable (rem n k):=by unfold rem;fun_prop
theorem rem_step(n k:ℕ){t:ℝ}(T:t≠ -1):
    rem n k t=extract n k+t*rem n (k+1) t:=by
  have E:=congrArg (eval t) (peel_factor n k)
  simp only [eval_mul,eval_X,eval_sub,eval_C,denom,eval_pow,eval_add,eval_one] at E
  unfold rem
  have D:1+t≠0:=fun A↦T (by linarith)
  field_simp [D]
  linear_combination -E

theorem rem_exact(n k:ℕ){t:ℝ}(T:t≠ -1):
    B n t=(∑j∈range k,extract n j*t^j)+t^k*rem n k t:=by
  induction k with
  |zero=>simp [rem,peel,B]
  |succ k ih=>
    rw [ih,sum_range_succ,rem_step n k T,pow_succ]
    ring

def remMass(n k:ℕ):ℝ:=∑i∈range (2*n+2),|(peel n k).coeff i|
theorem rem_bound {n:ℕ}(N:2≤n)(k:ℕ){t:ℝ}(T:0≤t):
    |rem n k t|≤remMass n k:=by
  have H:=peel_deg N k
  have E:(peel n k).natDegree<2*n+2:=by omega
  unfold rem remMass
  rw [abs_div,abs_of_pos (show 0 < (1+t)^(2*n+1) by positivity),div_le_iff₀ (by positivity),
    Polynomial.eval_eq_sum_range' E]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i I
  have L:=mem_range.mp I
  rw [abs_mul,abs_of_nonneg (pow_nonneg T i)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    t^i≤(1+t)^i:=pow_le_pow_left₀ T (by linarith) _
    _≤(1+t)^(2*n+1):=pow_le_pow_right₀ (by linarith) (by omega)

#print axioms rem_exact
#print axioms rem_bound
end AdS5CFT4.Localization.DGWRankPolynomial
