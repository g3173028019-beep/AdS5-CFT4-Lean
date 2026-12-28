import AdS5CFT4.Localization.DefectThetaRootProduct

/-! On the genuine uniformly spaced color holonomies each finite-rank
relative product is exactly the same cyclic row. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Finset

theorem root_add {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (n+1))
    (i j : Fin (n+1)) : w^(i+j).val = w^i.val*w^j.val := by
  rw [← pow_add,Fin.val_add]
  apply pow_eq_pow_of_modEq _ hw.pow_eq_one
  simp [Nat.ModEq]

theorem root_ratio {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (n+1))
    (i j : Fin (n+1)) : w^j.val/w^i.val = w^(j-i).val := by
  apply (div_eq_iff (pow_ne_zero _ (hw.ne_zero (by omega)))).mpr
  simpa using (root_add hw (j-i) i)

theorem root_row {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (n+1))
    (i : Fin (n+1)) (f : ℂ → ℂ) :
    (∏ j ∈ univ.erase i, f (w^j.val/w^i.val)) =
      ∏ j ∈ range n, f (w^(j+1)) := by
  have H : (∏ j ∈ univ.erase i, f (w^j.val/w^i.val)) =
      ∏ j ∈ univ.erase (0:Fin (n+1)), f (w^j.val) := by
    apply Finset.prod_equiv (Equiv.subRight i)
    · intro j
      simp [sub_eq_zero]
    · intro j hj
      rw [root_ratio hw i j]
      rfl
  rw [H,← Finset.filter_ne',Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  simpa using (Finset.prod_range (n:=n) (fun j => f (w^(j+1)))).symm

theorem root_row_reverse {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (n+1))
    (i : Fin (n+1)) (f : ℂ → ℂ) :
    (∏ j ∈ univ.erase i, f (w^i.val/w^j.val)) =
      ∏ j ∈ range n, f ((w⁻¹)^(j+1)) := by
  have H : (∏ j ∈ univ.erase i, f (w^i.val/w^j.val)) =
      ∏ j ∈ univ.erase i, f ((w⁻¹)^j.val/(w⁻¹)^i.val) := by
    apply prod_congr rfl
    intro j hj
    simp only [inv_pow,inv_div_inv]
  rw [H,root_row hw.inv]

theorem theta_shifted_removed {q w z : ℂ} {n : ℕ} (Q : ‖q‖<1)
    (hw : IsPrimitiveRoot w (n+1)) (hz : theta q z≠0) :
    (∏ j ∈ range n, theta q (z*w^(j+1))) =
      theta (q^(n+1)) (z^(n+1))/theta q z := by
  have H := theta_root_product Q (by omega : 0<n+1) hw z
  rw [Finset.prod_range_succ'] at H
  simp only [pow_zero,mul_one] at H
  exact (eq_div_iff hz).mpr (by simpa only [mul_comm] using H)

theorem theta_open_strip_nonzero {q z : ℂ} (Q : ‖q‖<1)
    (h1 : ‖q‖<‖z‖) (h2 : ‖z‖<1) : theta q z≠0 := by
  have hz : z≠0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt h1)
  unfold theta
  apply mul_ne_zero <;> apply poch_nonzero Q
  · intro n hn
    have H : ‖z*q^n‖<1 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) Q.le)).trans_lt h2
    rw [hn,norm_one] at H
    exact (lt_irrefl 1 H)
  · intro n hn
    have hqz : ‖q/z‖<1 := by rw [norm_div]; exact (div_lt_one ((norm_nonneg q).trans_lt h1)).mpr h1
    have H : ‖(q/z)*q^n‖<1 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) Q.le)).trans_lt hqz
    rw [hn,norm_one] at H
    exact (lt_irrefl 1 H)

#print axioms root_row
#print axioms theta_shifted_removed
end AdS5CFT4.Localization.DefectIndexTheta
