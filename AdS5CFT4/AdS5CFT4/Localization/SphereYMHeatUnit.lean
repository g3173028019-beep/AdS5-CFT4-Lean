import AdS5CFT4.Localization.SphereYMHeatCharacter
import AdS5CFT4.Localization.SphereYMHeatShiftGram

/-! Exact determinant integral for arbitrary translated Hermite rows
in the original variance-one Gaussian Cartan. -/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real
namespace AdS5CFT4.Localization.SphereYMHeat

def unitWeight {N : ℕ} (r s x : cartan N) : ℝ :=
  (Matrix.vandermonde (fun i ↦ x i+r i)).det *
  (Matrix.vandermonde (fun i ↦ x i+s i)).det

def unitIntegral {N : ℕ} (r s : cartan N) : ℝ :=
  ∫ x, unitWeight r s x ∂gaussianCartan N

theorem det_hermite {N : ℕ} (x : cartan N) :
    (Matrix.vandermonde x).det =
      ∑ p : Perm N, eps p * ∏ i, (hermiteR (p i)).eval (x i) := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j : Fin N ↦ hermiteR j.val) (fun j ↦ hermiteR_natDegree j.val)
    (fun j ↦ hermiteR_monic j.val), ←Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem unit_expand {N : ℕ} (r s x : cartan N) :
    unitWeight r s x =
      ∑ p : Perm N, ∑ q : Perm N, eps p*eps q*
        ∏ i,(hermiteR (p i)).eval (x i+r i)*(hermiteR (q i)).eval (x i+s i) := by
  unfold unitWeight
  rw [det_hermite,det_hermite]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  rw [Finset.prod_mul_distrib]
  ring

theorem unit_term_integrable {N : ℕ} (r s : cartan N) (p q : Perm N) :
    Integrable (fun x : cartan N ↦ eps p*eps q*
      ∏ i,(hermiteR (p i)).eval (x i+r i)*(hermiteR (q i)).eval (x i+s i))
      (gaussianCartan N) := by
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f := fun i : Fin N ↦ fun z : ℝ ↦ (hermiteR (p i)).eval (z+r i)*(hermiteR (q i)).eval (z+s i))
  intro i
  simpa [CharacteristicHeat.shiftedHermite,eval_comp] using
    integrable_gaussianPoly (CharacteristicHeat.shiftedHermite (p i) (r i) *
      CharacteristicHeat.shiftedHermite (q i) (s i)) 0

theorem unit_integrable {N : ℕ} (r s : cartan N) :
    Integrable (unitWeight r s) (gaussianCartan N) := by
  rw [show unitWeight r s = fun x ↦ ∑ p : Perm N, ∑ q : Perm N, eps p*eps q*
        ∏ i,(hermiteR (p i)).eval (x i+r i)*(hermiteR (q i)).eval (x i+s i) from funext (unit_expand r s)]
  exact integrable_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ unit_term_integrable r s p q))

theorem unit_gram {N : ℕ} (r s : cartan N) :
    unitIntegral r s =
      ∑ p : Perm N, ∑ q : Perm N, eps p*eps q*∏ i,shiftGram (p i) (q i) (r i) (s i) := by
  unfold unitIntegral
  simp_rw [unit_expand r s]
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ unit_term_integrable r s p q))]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _ ↦ unit_term_integrable r s p q)]
  apply sum_congr rfl;intro q _
  rw [integral_const_mul]
  congr 1
  simp_rw [shiftGram_actual]
  exact integral_fin_nat_prod_eq_prod (μ := fun _ : Fin N ↦ stdGaussian) (fun i : Fin N ↦ fun z : ℝ ↦ (hermiteR (p i)).eval (z+r i)*(hermiteR (q i)).eval (z+s i))

theorem unit_eq_partition (N : ℕ) : unitIntegral (0:cartan N) 0 = partition N := by
  simp [unitIntegral,unitWeight,partition,sourceIntegral,sourceWeight,weylWeight,pow_two]

theorem shiftGram_zero (n m : ℕ) :
    shiftGram n m 0 0 = if n=m then (n.factorial:ℝ) else 0 := by
  simpa [shiftGram,CharacteristicHeat.shiftedHermite] using (show gaussianPoly (hermiteR n*hermiteR m) 0 = _ from hermiteGram_zero_source n m)

private theorem diff_except {N : ℕ} (p q : Perm N) (H : p≠q) (j : Fin N) :
    ∃ i,i≠j ∧ p i≠q i := by
  by_contra! K
  apply H
  apply Equiv.ext;intro i
  by_cases J:i=j
  · subst i
    by_contra E
    let k := p.symm (q j)
    have T:k≠j := by intro F;exact E ((congrArg p F.symm).trans (p.apply_symm_apply (q j)))
    have C:q k=q j := (K k T).symm.trans (p.apply_symm_apply (q j))
    exact T (q.injective C)
  · exact K i J

theorem one_row_diagonal {N : ℕ} (j : Fin N) (a b : ℝ) (p q : Perm N)
    (H : p≠q) :
    (∏ i, shiftGram (p i) (q i) (singleSource j a i) (singleSource j b i))=0 := by
  obtain ⟨i,K,L⟩ := diff_except p q H j
  apply prod_eq_zero (mem_univ i)
  simp [singleSource,K,shiftGram_zero,Fin.val_ne_of_ne L]

theorem one_row_value {N : ℕ} (j : Fin N) (a b : ℝ) (p : Perm N) :
    (∏ i, shiftGram (p i) (p i) (singleSource j a i) (singleSource j b i))=
      (laguerre (p j)).eval (-(a*b))*normProduct N := by
  unfold normProduct
  rw [←Equiv.prod_comp p (fun i : Fin N ↦ (i.val.factorial:ℝ))]
  rw [←mul_prod_erase univ (fun i ↦ shiftGram (p i) (p i) (singleSource j a i) (singleSource j b i)) (mem_univ j),
      ←mul_prod_erase univ (fun i ↦ ((p i).val.factorial:ℝ)) (mem_univ j)]
  have R : (∏ i ∈ univ.erase j, shiftGram (p i) (p i) (singleSource j a i) (singleSource j b i)) =
    ∏ i ∈ univ.erase j, ((p i).val.factorial:ℝ) := by
    apply prod_congr rfl;intro i hi
    simp [singleSource,ne_of_mem_erase hi,shiftGram_zero]
  rw [R]
  simp only [singleSource,ite_true,shiftGram_diag]
  ring

theorem one_row_integral {N : ℕ} (j : Fin N) (a b : ℝ) :
    unitIntegral (singleSource j a) (singleSource j b) =
      ∑ p : Perm N, (laguerre (p j)).eval (-(a*b))*normProduct N := by
  rw [unit_gram]
  apply sum_congr rfl;intro p _
  rw [sum_eq_single p]
  · rw [one_row_value]
    have S : eps p*eps p=1 := by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit
    rw [S,one_mul]
  · intro q _ h;rw [one_row_diagonal j a b p q h.symm,mul_zero]
  · simp

theorem unit_Laguerre (N : ℕ) (a b : ℝ) :
    (∑ j : Fin N, unitIntegral (singleSource j a) (singleSource j b)) =
      partition N * ∑ j : Fin N,(laguerre j).eval (-(a*b)) := by
  simp_rw [one_row_integral]
  rw [sum_comm,partition_exact]
  have R (p : Perm N) :
      (∑ j : Fin N,(laguerre (p j)).eval (-(a*b))*normProduct N) =
       (∑ j : Fin N,(laguerre j).eval (-(a*b)))*normProduct N := by
    rw [←sum_mul]; exact congrArg (fun v : ℝ ↦ v*normProduct N) (Equiv.sum_comp p (fun i : Fin N ↦ (laguerre i).eval (-(a*b))))
  simp only [R,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms unit_gram
#print axioms unit_Laguerre
end AdS5CFT4.Localization.SphereYMHeat
