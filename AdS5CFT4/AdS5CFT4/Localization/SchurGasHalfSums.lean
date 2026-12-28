import AdS5CFT4.Localization.SchurGasTrace
/-! # Reindex original odd Fourier spectrum by paired positive levels
For the physical nome q=r², the measured traces are exactly
Λ₁=2r S₁(q), Λ₂=2r² S₂(q), not fitted to index coefficients.
Absolute summability, integer translation and positive/negative
index decomposition justify the reindexing.
-/
noncomputable section
open Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def scaled1(q:ℝ)(n:ℕ):ℝ:=q^n/(1+q^(2*n+1))
def scaled2(q:ℝ)(n:ℕ):ℝ:=q^(2*n)/(1+q^(2*n+1))^2
def S1(q:ℝ):ℝ:=∑'n:ℕ,scaled1 q n
def S2(q:ℝ):ℝ:=∑'n:ℕ,scaled2 q n
theorem lambda_succ{r:ℝ}(R:0<r)(n:ℕ):lambda r (↑(n+1):ℤ)=r*scaled1 (r^2) n:=by
  unfold lambda scaled1
  rw [level_nat_succ]
  simp only [pow_add,pow_mul,pow_one]
  ring
theorem lambda_neg{r:ℝ}(R:0<r)(n:ℕ):lambda r (-(n:ℤ))=r*scaled1 (r^2) n:=by
  rw [←even_pair r (-(n:ℤ)),show 1- -(n:ℤ)= (↑(n+1):ℤ) by push_cast;ring,lambda_succ R]
theorem scaled1_bound{q:ℝ}(Q:0<q)(n:ℕ):0 ≤ scaled1 q n ∧ scaled1 q n≤q^n:=by
  unfold scaled1
  exact ⟨by positivity,div_le_self (by positivity) (le_add_of_nonneg_right (pow_nonneg Q.le _))⟩
theorem scaled2_bound{q:ℝ}(Q:0<q)(n:ℕ):0 ≤ scaled2 q n ∧ scaled2 q n≤(q^2)^n:=by
  unfold scaled2
  rw [pow_mul]
  refine ⟨by positivity,div_le_self (by positivity) ?_⟩
  have H:0≤q^(2*n+1):=by positivity
  nlinarith
theorem scaled1_sum{q:ℝ}(Q:0<q)(Q1:q<1):Summable (scaled1 q):=
  Summable.of_nonneg_of_le (fun n↦(scaled1_bound Q n).1) (fun n↦(scaled1_bound Q n).2)
    (summable_geometric_of_lt_one Q.le Q1)
theorem scaled2_sum{q:ℝ}(Q:0<q)(Q1:q<1):Summable (scaled2 q):=
  Summable.of_nonneg_of_le (fun n↦(scaled2_bound Q n).1) (fun n↦(scaled2_bound Q n).2)
    (summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith))
theorem scaled_squared{r:ℝ}(R:0<r)(n:ℕ):
    (r*scaled1 (r^2) n)^2=r^2*scaled2 (r^2) n:=by
  unfold scaled1 scaled2
  rw [mul_pow,div_pow,←pow_mul,Nat.mul_comm n 2]

theorem total_scaled{r:ℝ}(R:0<r)(R1:r<1):total r=2*r*S1 (r^2):=by
  let f:ℤ→ℝ:=fun p↦lambda r (p+1)
  have A:Summable f:=by
    unfold f
    exact (weight_summable R R1).comp_injective (Equiv.addRight (1:ℤ)).injective
  have H:total r=∑'p:ℤ,f p:=((Equiv.addRight (1:ℤ)).tsum_eq (lambda r)).symm
  rw [H,←tsum_nat_add_neg_add_one A]
  have E:∀n:ℕ,f n+f (-(↑n+1))=2*r*scaled1 (r^2) n:=by
    intro n
    unfold f
    rw [show (n:ℤ)+1=(↑(n+1):ℤ) by push_cast;ring,
      show -(↑(n+1):ℤ)+1= -(n:ℤ) by push_cast;ring,lambda_succ R,lambda_neg R]
    ring
  simp_rw [E,tsum_mul_left,S1]
theorem second_scaled{r:ℝ}(R:0<r)(R1:r<1):secondTrace r=2*r^2*S2 (r^2):=by
  let f:ℤ→ℝ:=fun p↦(lambda r (p+1))^2
  have A:Summable f:=by
    unfold f
    exact (squares_summable R R1).comp_injective (Equiv.addRight (1:ℤ)).injective
  have H:secondTrace r=∑'p:ℤ,f p:=((Equiv.addRight (1:ℤ)).tsum_eq (fun p:ℤ↦(lambda r p)^2)).symm
  rw [H,←tsum_nat_add_neg_add_one A]
  have E:∀n:ℕ,f n+f (-(↑n+1))=2*r^2*scaled2 (r^2) n:=by
    intro n
    unfold f
    rw [show (n:ℤ)+1=(↑(n+1):ℤ) by push_cast;ring,
      show -(↑(n+1):ℤ)+1= -(n:ℤ) by push_cast;ring,lambda_succ R,lambda_neg R,scaled_squared R]
    ring
  simp_rw [E,tsum_mul_left,S2]

/-- The physical rank-two nome factor in Eq.(5) is q⁻¹ = r⁻²,
and Δ₂=1. Here its actual canonical coefficient is proved
from the measured gas. Physical holonomy/cn identification external. -/
theorem physical_rankTwo{r:ℝ}(R:0<r)(R1:r<1):
    spectralCanonical 2 r/r^2=2*(S1 (r^2))^2-S2 (r^2):=by
  rw [rankTwo R R1,total_scaled R R1,second_scaled R R1]
  field_simp [R.ne'] <;>ring
#print axioms total_scaled
#print axioms second_scaled
#print axioms physical_rankTwo
end AdS5CFT4.Localization.SchurGas
