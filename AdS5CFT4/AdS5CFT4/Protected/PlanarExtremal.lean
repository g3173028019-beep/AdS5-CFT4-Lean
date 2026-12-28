import AdS5CFT4.Protected.PlanarSingleCycle

/-! # A planar single-trace extremal OPE coefficient beyond power counting
For two incoming genuine matrix traces of degree 2 and k, and one outgoing of
degree k+2, the finite-N Gaussian cut keeps every splitting. Exactly the two
empty-strand endpoints survive after scaling by N^(k+1). Thus the coefficient
is 2 k (k+2) before the standard external normalizations. The k=2 case includes
the multiplicity for two equal external trace degrees automatically. -/
noncomputable section
namespace AdS5CFT4.Protected.TraceSplit
open Finset Filter MvPolynomial
open scoped Topology Classical
open Perturbative.BargmannTransport

private theorem inner_nsmul {N : ℕ} (F G : P N) (m : ℕ) :
    Gaussian.inner F (m • G) = (m:ℂ)*Gaussian.inner F G := by
  induction m with
  | zero => simp [Gaussian.inner_coeff]
  | succ m ih => rw [succ_nsmul,Perturbative.BargmannTransport.inner_add_right,ih];push_cast;ring

theorem tr_zero (N : ℕ) : tr N 0 = (N:P N) := by simp [tr]

def contribution (k r N : ℕ) : ℂ :=
  Gaussian.inner (tr N k) (tr N r * tr N (k-r)) / (N:ℂ)^(k+1)

private theorem leading_edge (k : ℕ) (hk : 2≤k) :
    Tendsto (contribution k 0) atTop (𝓝 (k:ℂ)) := by
  apply (normalized_single k hk).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℂ)≠0 := by exact_mod_cast (show N≠0 by omega)
  rw [contribution,tr_zero,Nat.sub_zero,←nsmul_eq_mul,inner_nsmul,pow_succ]
  field_simp

private theorem leading_piece (k : ℕ) (hk : 2≤k) {r : ℕ} (hr : r≤k) :
    Tendsto (contribution k r) atTop (𝓝 ((if r=0 then (k:ℂ) else 0) +
                                          (if r=k then (k:ℂ) else 0))) := by
  have kn : k≠0 := by omega
  by_cases h0 : r=0
  · subst r; simpa [Ne.symm kn] using leading_edge k hk
  by_cases he : r=k
  · subst r
    simp only [if_neg kn,if_pos rfl,zero_add]
    apply (leading_edge k hk).congr
    intro N
    simp [contribution, mul_comm]
  · simp only [if_neg h0,if_neg he,add_zero]
    have h := split_lower_order r (k-r) (by omega) (by omega)
    unfold contribution
    simpa only [Nat.add_sub_of_le hr] using h

theorem finite_extremal_sum (k N : ℕ) :
    Gaussian.inner (tr N 2 * tr N k) (tr N (k+2)) / (N:ℂ)^(k+1) =
      ((k+2:ℕ):ℂ) * ∑ r ∈ range (k+1), contribution k r N := by
  rw [measured_extremal, inner_nsmul,inner_sum_right,mul_div_assoc,Finset.sum_div]
  rfl

theorem planar_extremal (k : ℕ) (hk : 2≤k) :
    Tendsto (fun N => Gaussian.inner (tr N 2*tr N k) (tr N (k+2))/(N:ℂ)^(k+1))
      atTop (𝓝 (2*(k:ℂ)*(k+2))) := by
  have h := tendsto_finsetSum (range (k+1)) (fun r hr =>
      leading_piece k hk (Nat.le_of_lt_succ (mem_range.mp hr)))
  have h' := h.const_mul ((k+2:ℕ):ℂ)
  have hv : ((k+2:ℕ):ℂ)*(∑ r ∈ range (k+1),
      ((if r=0 then (k:ℂ) else 0)+(if r=k then (k:ℂ) else 0))) = 2*(k:ℂ)*(k+2) := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq'];ring
  rw [hv] at h'
  exact h'.congr (fun N => (finite_extremal_sum k N).symm)

end AdS5CFT4.Protected.TraceSplit
#print axioms AdS5CFT4.Protected.TraceSplit.planar_extremal
