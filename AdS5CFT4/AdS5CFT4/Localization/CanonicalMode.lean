import AdS5CFT4.Localization.CanonicalCoefficients

/-! # Extracting one exterior coefficient with logarithmic accuracy
Tilt the positive Bernoulli factors until the requested coefficient is
an actual mode. The price compared with the tilted partition is at most
log(N+1), uniformly for arbitrary nonidentical positive weights. -/
open Real Finset Set
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.CanonicalCoefficients

theorem term_le_partition {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i,0≤w i)
    {y : ℝ} (hy : 0≤y) {k : ℕ} (hk : k≤n) :
    c n w k*y^k≤ ∏ i : Fin n,(1+y*w i) := by
  rw [eval_sum]
  exact single_le_sum (f:=fun j : ℕ ↦ c n w j*y^j)
    (fun j _ ↦ mul_nonneg (nonneg n w hw _) (pow_nonneg hy _)) (mem_range.mpr (by omega))

theorem coefficient_mode {n k : ℕ} (hk : 0<k) (hkn : k≤n) (w : Fin n → ℝ)
    (hw : ∀ i,0<w i) :
    ∃ y : ℝ,0<y ∧ (∏ i : Fin n,(1+y*w i)) ≤ (n+1:ℝ)*(c n w k*y^k) := by
  let A := c n w ((k:ℤ)-1)
  let B := c n w (k:ℤ)
  have a : 0<A := interior_pos n w hw _ (by omega) (by omega)
  have b : 0<B := interior_pos n w hw _ (by omega) (by omega)
  let y := A/B
  have hy : 0<y := div_pos a b
  let f := fun j : ℕ ↦ c n w (j:ℤ)*y^j
  have left_ (j : ℕ) (hj : j<k) : f j≤f (j+1) := by
    by_cases boundary : j+1=k
    · have e : (j:ℤ)=(k:ℤ)-1 := by omega
      have h : c n w j=c n w (j+1:ℕ)*y := by
        rw [boundary,e];change A=B*(A/B);field_simp
      change c n w j*y^j ≤ c n w (j+1:ℕ)*y^(j+1)
      rw [pow_succ, h];ring_nf;exact le_rfl
    · have q := toeplitz n w (fun i ↦ (hw i).le) ((j:ℤ)+1) ((k:ℤ)-1) (by omega)
      simp only [add_sub_cancel_right,sub_add_cancel] at q
      have e : c n w j≤c n w (j+1:ℕ)*y := by
        change _ ≤ _*(A/B);rw [←mul_div_assoc,le_div_iff₀ b];exact_mod_cast q
      exact (mul_le_mul_of_nonneg_right e (pow_nonneg hy.le _)).trans_eq (by unfold f;rw [pow_succ];ring)
  have right_ (j : ℕ) (hj : k≤j) : f (j+1)≤f j := by
    have q := toeplitz n w (fun i ↦ (hw i).le) (k:ℤ) (j:ℤ) (by omega)
    have e : c n w (j+1:ℕ)*y≤c n w j := by
      change _*(A/B)≤_;rw [←mul_div_assoc,div_le_iff₀ b]
      push_cast;exact (mul_comm _ _).le.trans (q.trans_eq (mul_comm ..))
    calc
      f (j+1) = (c n w (j+1:ℕ)*y)*y^j := by unfold f;rw [pow_succ];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e (pow_nonneg hy.le _)
  have lower : MonotoneOn f (Set.Iic k) := monotoneOn_of_le_succ ordConnected_Iic
    (fun j _ _ hj ↦ left_ j (by change j+1≤k at hj;omega))
  have upper := antitoneOn_nat_Ici_of_succ_le right_
  have max_ (j : ℕ) : f j≤f k := by
    rcases le_total j k with h|h
    · exact lower (show j≤k from h) (show k≤k from le_rfl) h
    · exact upper (show k≤k from le_rfl) (show k≤j from h) h
  refine ⟨y,hy,?_⟩
  rw [eval_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1),f k := sum_le_sum (fun j _ ↦ max_ j)
    _ = _ := by simp [f]
#print axioms coefficient_mode
end AdS5CFT4.Localization.CanonicalCoefficients
