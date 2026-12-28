import AdS5CFT4.Localization.WallHiggsCharacteristic
import AdS5CFT4.Localization.WallHiggsNilpotentCone

/-! Full complex FI moment-map image at every finite rank:
the literal characteristic polynomial is both necessary and sufficient.
No real D-flat/GIT quotient is assumed in the converse. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Polynomial

noncomputable def fiPoly (ζ : ℕ → ℂ) (N : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range N, (X-C (cumulative ζ N j))

theorem fiPoly_step (ζ : ℕ → ℂ) (k : ℕ) :
    fiPoly ζ (k+1) = X*(fiPoly ζ k).comp (X-C (ζ k)) := by
  unfold fiPoly
  rw [Finset.prod_range_succ,cumulative_last,Polynomial.prod_comp]
  simp only [map_zero,sub_zero,sub_comp,X_comp,C_comp]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [cumulative_succ ζ (Finset.mem_range.mp hj), map_add]
  ring

theorem singular_range_le {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : M.det=0) : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ n := by
  let f := M.mulVecLin
  have hrank := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi,Fintype.card_fin] at hrank
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.mp hbot
    have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hd := (Matrix.isUnit_iff_isUnit_det M).mp hu
    rw [h] at hd
    exact not_isUnit_zero hd
  have hp : 0 < Module.finrank ℂ (LinearMap.ker f) :=
    Nat.pos_of_ne_zero (fun h0 => hk (Submodule.finrank_eq_zero.mp h0))
  change Module.finrank ℂ (LinearMap.range f) ≤ n
  omega

theorem fi_factor {k : ℕ} (M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (ζ : ℕ → ℂ) (h : M.charpoly=fiPoly ζ (k+1)) :
    ∃ A : Matrix (Fin (k+1)) (Fin k) ℂ, ∃ B : Matrix (Fin k) (Fin (k+1)) ℂ,
      A*B=M ∧ (B*A-Matrix.scalar (Fin k) (ζ k)).charpoly=fiPoly ζ k := by
  have hd : M.det=0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff,h,fiPoly_step,Polynomial.coeff_zero_eq_eval_zero]
    simp
  obtain ⟨A,B,hAB⟩ := rank_factor M (singular_range_le M hd)
  have hchar : M.charpoly = X*(B*A).charpoly := by
    rw [← hAB, Matrix.charpoly_mul_comm_of_le _ _ (by simp)]
    simp
  have H : (B*A).charpoly=(fiPoly ζ k).comp (X-C (ζ k)) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
    rw [← hchar, h, fiPoly_step]
  refine ⟨A,B,hAB,?_⟩
  rw [Matrix.charpoly_sub_scalar,H,Polynomial.comp_assoc]
  have hcancel : ((X:ℂ[X])-C (ζ k)).comp (X+C (ζ k)) = X := by simp
  rw [hcancel,comp_X]

theorem append_fiFlat (Q : Quiver) (k : ℕ) (ζ : ℕ → ℂ)
    (A : Matrix (Fin (k+1)) (Fin k) ℂ) (B : Matrix (Fin k) (Fin (k+1)) ℂ)
    (h : fiFlat Q ζ k) (hBA : B*A-Matrix.scalar (Fin k) (ζ k) = moment Q k) :
    fiFlat (appendArrow Q k A B) ζ (k+1) := by
  intro j hj
  rw [append_low_moment Q k A B (by omega)]
  by_cases he : j=k
  · subst j
    simpa [appendArrow] using sub_eq_iff_eq_add.mp hBA
  · simpa [appendArrow, Function.update_of_ne he] using h j (by omega)

theorem fi_converse (ζ : ℕ → ℂ) (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ)
    (h : M.charpoly=fiPoly ζ N) :
    ∃ Q : Quiver, fiFlat Q ζ N ∧ moment Q N=M := by
  induction N with
  | zero =>
    refine ⟨⟨fun _ => 0, fun _ => 0⟩, ?_, ?_⟩
    · intro k hk; omega
    · ext i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨A,B,hAB,hBA⟩ := fi_factor M ζ h
    obtain ⟨Q,hQ,hM⟩ := ih (B*A-Matrix.scalar (Fin k) (ζ k)) hBA
    refine ⟨appendArrow Q k A B,append_fiFlat Q k ζ A B hQ hM.symm,?_⟩
    rw [append_high_moment,hAB]

theorem fi_complex_image_iff (ζ : ℕ → ℂ) (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    M.charpoly=fiPoly ζ N ↔ ∃ Q : Quiver, fiFlat Q ζ N ∧ moment Q N=M := by
  constructor
  · exact fi_converse ζ N M
  · rintro ⟨Q,hQ,rfl⟩
    exact characteristic_fi Q ζ N hQ

#print axioms fi_complex_image_iff
end AdS5CFT4.Localization.WallHiggs
