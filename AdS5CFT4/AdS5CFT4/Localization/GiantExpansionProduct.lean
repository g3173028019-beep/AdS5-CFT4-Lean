import Mathlib
/-! # Positive finite q-products, uniformly bounded away from zero
The half-BPS finite-rank Hilbert denominator uses product
(1-q^j), 0≤q<1. The later alternating giant expansion has the same
denominator at every number of giants. Prove a true uniform positive
bound by the geometric tail estimate, so no asymptotic q-binomial
interchanges are merely asserted.
-/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.GiantExpansionProduct

def tail(q:ℝ)(N k:ℕ):ℝ:=∏j∈range k,(1-q^(N+j+1))
def poch(q:ℝ)(k:ℕ):ℝ:=tail q 0 k
theorem tail_zero(q:ℝ)(N:ℕ):tail q N 0=1:=by simp [tail]
theorem tail_succ(q:ℝ)(N k:ℕ):tail q N (k+1)=tail q N k*(1-q^(N+k+1)):=by rw [tail,prod_range_succ];rfl
theorem tail_append(q:ℝ)(N k l:ℕ):tail q N (k+l)=tail q N k*tail q (N+k) l:=by
  unfold tail;rw [prod_range_add];simp only [add_assoc]
theorem tail_positive{q:ℝ}(Q:0≤q)(R:q<1)(N k:ℕ):0<tail q N k:=by
  unfold tail
  apply prod_pos
  intro i _
  exact sub_pos.mpr (pow_lt_one₀ Q R (by omega:N+i+1≠0))
theorem tail_le_one{q:ℝ}(Q:0≤q)(R:q<1)(N k:ℕ):tail q N k≤1:=by
  unfold tail
  apply prod_le_one₀
  · intro i _;exact sub_nonneg.mpr (pow_le_one₀ Q R.le)
  · intro i _;nlinarith [pow_nonneg Q (N+i+1)]
theorem tail_lower{q:ℝ}(Q:0≤q)(R:q<1)(N k:ℕ):
    1-(∑i∈range k,q^(N+i+1))≤tail q N k:=by
  induction k with
  | zero=>simp [tail]
  | succ k ih=>
    rw [sum_range_succ,tail_succ]
    have A:0≤q^(N+k+1):=pow_nonneg Q _
    have B:0≤1-q^(N+k+1):=sub_nonneg.mpr (pow_le_one₀ Q R.le)
    have H:=mul_le_mul_of_nonneg_right ih B
    have C:0≤(∑i∈range k,q^(N+i+1)):=sum_nonneg (fun i _↦pow_nonneg Q _)
    nlinarith only [H,mul_nonneg A C]
theorem tail_sum_bound{q:ℝ}(Q:0≤q)(R:q<1)(N k:ℕ):
    (∑i∈range k,q^(N+i+1))≤q^(N+1)/(1-q):=by
  have E:(∑i∈range k,q^(N+i+1))=q^(N+1)*∑i∈range k,q^i:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show N+i+1=N+1+i by omega,pow_add]
  rw [E]
  have H:=(summable_geometric_of_lt_one Q R).sum_le_tsum (range k) (fun i _↦pow_nonneg Q i)
  rw [tsum_geometric_of_lt_one Q R] at H
  exact (mul_le_mul_of_nonneg_left H (pow_nonneg Q _)).trans_eq (by ring)
theorem uniform_poch_lower{q:ℝ}(Q:0≤q)(R:q<1):∃δ:ℝ,0<δ∧∀k:ℕ,δ≤poch q k:=by
  have L:Tendsto (fun k:ℕ↦q^(k+1)/(1-q)) atTop (𝓝 0):=by
    have T:=tendsto_pow_atTop_nhds_zero_of_lt_one Q R
    have U:=(T.const_mul q).div_const (1-q)
    simp only [mul_zero,zero_div] at U
    exact U.congr fun k↦by rw [pow_succ,mul_comm (q^k)]
  obtain ⟨K,K₀⟩:=((L.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))).exists)
  refine ⟨poch q K/2,div_pos (tail_positive Q R 0 K) (by norm_num),?_⟩
  intro k
  rcases le_total K k with H|H
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le H
    unfold poch
    rw [tail_append]
    have B:=tail_lower Q R K l
    have S:=tail_sum_bound Q R K l
    have C:1/2≤tail q K l:=by linarith
    have D:=mul_le_mul_of_nonneg_left C (tail_positive Q R 0 K).le
    simpa [div_eq_mul_inv] using D
  · obtain ⟨l,E⟩:=Nat.exists_eq_add_of_le H
    have P:poch q K=poch q k*tail q k l:=by
      unfold poch
      rw [E,tail_append]
      simp
    have D:=mul_le_mul_of_nonneg_left (tail_le_one Q R k l) (tail_positive Q R 0 k).le
    change poch q k*tail q k l ≤ poch q k*1 at D
    rw [←P,mul_one] at D
    exact (div_le_self (tail_positive Q R 0 K).le (by norm_num)).trans D
#print axioms tail_lower
#print axioms uniform_poch_lower
end AdS5CFT4.Localization.GiantExpansionProduct
