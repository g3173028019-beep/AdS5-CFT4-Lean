import AdS5CFT4.Localization.DGWRankPolynomial
/-! Exact negative-coupling Borel obstruction of the original finite-rank
Jacobi numerator. The pole order is not inferred from the first several
weak coefficients: evaluation at −1 has a closed Vandermonde value for
every genuine gauge rank. -/
noncomputable section
open Polynomial Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankPolynomial

theorem jac_even_neg_one(n shift:ℕ):
    (jacPoly n shift).eval (-1) = (jacPoly n shift).eval 1:=by
  unfold jacPoly
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,pow_mul,neg_one_sq,one_pow,mul_one]

theorem Q_at_minus_one {n:ℕ}(H:2≤n):
    (Q n).eval (-1) = -2*(n:ℝ)^2*(n-1:ℝ)*((2*n).choose n:ℝ):=by
  rw [original_expression H (by norm_num : (-1:ℝ) ≠ 1)]
  rw [jac_even_neg_one,jac_even_neg_one,at_one,at_one,show n+1+(n-1)=2*n by omega]
  ring

theorem Q_at_minus_one_negative {n:ℕ}(H:2≤n):(Q n).eval (-1)<0:=by
  rw [Q_at_minus_one H]
  have A:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have C:(0:ℝ)<((2*n).choose n:ℝ):=by exact_mod_cast (Nat.choose_pos (show n≤2*n by omega))
  have N:0<(n-1:ℝ):=by
    have E:(2:ℝ)≤n:=by exact_mod_cast H
    linarith
  have E:(0:ℝ)<2*(n:ℝ)^2*(n-1:ℝ)*((2*n).choose n:ℝ):=by positivity
  linarith only [E]

theorem B_scaled {n:ℕ}{t:ℝ}(H:t≠ -1):
    (1+t)^(2*n+1)*B n t=(Q n).eval t:=by
  unfold B
  have D:1+t≠0:=fun A↦H (by linarith)
  field_simp [D]

theorem B_exact_pole {n:ℕ}(H:2≤n):
    Tendsto (fun t:ℝ↦(1+t)^(2*n+1)*B n t) (𝓝[>] (-1)) (𝓝 (-2*(n:ℝ)^2*(n-1:ℝ)*((2*n).choose n:ℝ))):=by
  rw [←Q_at_minus_one H]
  apply ((Q n).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t A
  exact (B_scaled (ne_of_gt A)).symm

#print axioms Q_at_minus_one
#print axioms Q_at_minus_one_negative
#print axioms B_exact_pole
end AdS5CFT4.Localization.DGWRankPolynomial
