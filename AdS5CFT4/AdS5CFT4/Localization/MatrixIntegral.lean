import AdS5CFT4.Localization.Hermite
import Mathlib.Data.Fintype.Perm

/-! # Gaussian Weyl normalization and the finite-rank Wilson orbital trace -/
open MeasureTheory ProbabilityTheory Polynomial Finset Matrix
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization

private theorem hermite_det {N} (x : cartan N) :
    (Matrix.vandermonde x).det = ∑ p : Equiv.Perm (Fin N), eps p *
      ∏ i, (hermiteR (p i)).eval (x i) := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j : Fin N ↦ hermiteR j.val) (fun j ↦ hermiteR_natDegree j.val)
    (fun j ↦ hermiteR_monic j.val), ← Matrix.det_transpose, Matrix.det_apply']
  rfl

private def hTerm {N} (p q : Equiv.Perm (Fin N)) (h x : cartan N) : ℝ :=
  eps p * eps q * ∏ i, ((hermiteR (p i)).eval (x i) *
    (hermiteR (q i)).eval (x i) * Real.exp (h i * x i))

private theorem hTerm_integrable {N} (p q : Equiv.Perm (Fin N)) (h : cartan N) :
    Integrable (hTerm p q h) (gaussianCartan N) := by
  unfold hTerm
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f := fun i : Fin N ↦ fun z : ℝ ↦
    ((hermiteR (p i)).eval z * (hermiteR (q i)).eval z * Real.exp (h i * z)))
  intro i
  simpa only [eval_mul] using integrable_gaussianPoly (hermiteR (p i) * hermiteR (q i)) (h i)

private theorem source_hExpand {N} (h x : cartan N) :
    sourceWeight h x = ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin N), hTerm p q h x := by
  unfold sourceWeight weylWeight hTerm
  rw [pow_two, hermite_det]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro q _
  simp only [Finset.prod_mul_distrib]
  ring

theorem sourceIntegral_hermite_formula {N} (h : cartan N) :
    sourceIntegral h = ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin N), eps p * eps q *
    ∏ i, hermiteGram (p i) (q i) (h i) := by
  unfold sourceIntegral
  simp_rw [source_hExpand]
  rw [integral_finsetSum _ (fun p _ ↦
    integrable_finsetSum _ (fun q _ ↦ hTerm_integrable p q h))]
  apply sum_congr rfl; intro p _
  rw [integral_finsetSum _ (fun q _ ↦ hTerm_integrable p q h)]
  apply sum_congr rfl; intro q _
  unfold hTerm
  rw [integral_const_mul]
  congr 1
  simpa only [hermiteGram, gaussianPoly, eval_mul] using
    (integral_fin_nat_prod_eq_prod (μ := fun _ : Fin N ↦ stdGaussian) (fun i : Fin N ↦
      fun z : ℝ ↦ (hermiteR (p i)).eval z * (hermiteR (q i)).eval z * Real.exp (h i * z)))

/-- Product of the factorial Hermite norms, without the Weyl permutation factor. -/
def normProduct (N : ℕ) : ℝ := ∏ i : Fin N, (i.val.factorial : ℝ)

theorem normProduct_pos (N : ℕ) : 0 < normProduct N := by
  apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos i.val

private theorem eps_self {N} (p : Equiv.Perm (Fin N)) : eps p * eps p = 1 := by
  exact_mod_cast Int.isUnit_mul_self p.sign.isUnit

private theorem normPerm {N} (p : Equiv.Perm (Fin N)) :
    (∏ i, ((p i).val.factorial : ℝ)) = normProduct N :=
  Equiv.prod_comp p (fun i : Fin N ↦ (i.val.factorial : ℝ))

private theorem offdiag_zero {N} (p q : Equiv.Perm (Fin N)) (hpq : p ≠ q) :
    (∏ i, hermiteGram (p i) (q i) 0) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! H
    exact hpq (Equiv.ext H)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hermiteGram_zero_source, Fin.val_ne_of_ne hi]

/-- Gaussian Mehta integral for labelled unit-variance real eigenvalues,
including its exact Weyl-group prefactor. -/
theorem partition_exact (N : ℕ) : partition N = (N.factorial : ℝ) * normProduct N := by
  rw [partition, sourceIntegral_hermite_formula]
  have row (p : Equiv.Perm (Fin N)) :
      (∑ q : Equiv.Perm (Fin N), eps p * eps q *
       ∏ i, hermiteGram (p i) (q i) ((0 : cartan N) i)) = normProduct N := by
    rw [Finset.sum_eq_single p]
    · simp only [Pi.zero_apply, hermiteGram_zero_source, ite_true, eps_self, one_mul, normPerm]
    · intro q _ h
      simp only [Pi.zero_apply, offdiag_zero p q h.symm, mul_zero]
    · simp
  simp only [row, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

theorem partition_pos (N : ℕ) : 0 < partition N := by
  rw [partition_exact]; exact mul_pos (by exact_mod_cast Nat.factorial_pos N) (normProduct_pos N)

/-- A nontrivial pairing of permutations must disagree even after one chosen
label is exempted; thus a single exponential insertion cannot repair it. -/
private theorem diff_away {N} (p q : Equiv.Perm (Fin N)) (hpq : p ≠ q) (j : Fin N) :
    ∃ i, i ≠ j ∧ p i ≠ q i := by
  by_contra! H
  apply hpq
  apply Equiv.ext; intro i
  by_cases hij : i = j
  · subst i
    by_contra hn
    let k := p.symm (q j)
    have hk : k ≠ j := by
      intro h; exact hn (by rw [← h]; exact (p.apply_symm_apply _).trans (congrArg q h).symm)
    have he : q k = q j := by rw [← H k hk]; exact p.apply_symm_apply _
    exact hk (q.injective he)
  · exact H i hij

private theorem offdiag_single {N} (p q : Equiv.Perm (Fin N)) (hpq : p ≠ q)
    (j : Fin N) (t : ℝ) :
    (∏ i, hermiteGram (p i) (q i) (singleSource j t i)) = 0 := by
  obtain ⟨i, hij, hi⟩ := diff_away p q hpq j
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [singleSource, hij, hermiteGram_zero_source, Fin.val_ne_of_ne hi]

def orbital (n : ℕ) (t : ℝ) : ℝ := hermiteGram n n t / (n.factorial : ℝ)

private theorem diag_single {N} (p : Equiv.Perm (Fin N)) (j : Fin N) (t : ℝ) :
    (∏ i, hermiteGram (p i) (p i) (singleSource j t i)) =
      orbital (p j) t * normProduct N := by
  rw [← normPerm p]
  rw [← mul_prod_erase univ (fun i ↦ hermiteGram (p i) (p i) (singleSource j t i)) (mem_univ j),
    ← mul_prod_erase univ (fun i ↦ ((p i).val.factorial : ℝ)) (mem_univ j)]
  have h : (∏ i ∈ univ.erase j, hermiteGram (p i) (p i) (singleSource j t i)) =
      ∏ i ∈ univ.erase j, ((p i).val.factorial : ℝ) := by
    apply prod_congr rfl; intro i hi
    simp [singleSource, ne_of_mem_erase hi, hermiteGram_zero_source]
  rw [h, ← mul_assoc, orbital, div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero (p j).val)]
  simp [singleSource]

private theorem sourceIntegral_single {N} (j : Fin N) (t : ℝ) :
    sourceIntegral (singleSource j t) =
      ∑ p : Equiv.Perm (Fin N), orbital (p j) t * normProduct N := by
  rw [sourceIntegral_hermite_formula]
  apply sum_congr rfl; intro p _
  rw [Finset.sum_eq_single p]
  · rw [eps_self, one_mul, diag_single]
  · intro q _ h
    rw [offdiag_single p q h.symm j t, mul_zero]
  · simp

/-- Exact normalized Wilson integral, now a sum of N computable one-dimensional
diagonal Gaussian integrals, from finite-rank Fubini and orthogonality. -/
theorem wilson_orbital_trace (N : ℕ) (t : ℝ) :
    wilson N t = (∑ i : Fin N, orbital i t) / N := by
  unfold wilson
  simp_rw [sourceIntegral_single]
  rw [Finset.sum_comm, partition_exact]
  have row (p : Equiv.Perm (Fin N)) :
      (∑ i, orbital (p i) t * normProduct N) = (∑ i : Fin N, orbital i t) * normProduct N := by
    rw [← sum_mul, Equiv.sum_comp p (fun i : Fin N ↦ orbital i t)]
  simp only [row, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hn : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hz := (normProduct_pos N).ne'
  by_cases H : N = 0
  · simp [H]
  · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast H
    field_simp
    <;> ring

#print axioms partition_exact
#print axioms wilson_orbital_trace

end AdS5CFT4.Localization
