import AdS5CFT4.Localization.WallHiggsMoment
import Mathlib.Analysis.Real.Sqrt

/-! Actual real representatives of the nonzero regular nilpotent Higgs
branch. A_k embeds the initial coordinates with weights sqrt(k-j);
B_k lowers from the next coordinate with weights sqrt(j+1). -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Real

noncomputable def ladderA (k : ℕ) : Matrix (Fin (k+1)) (Fin k) ℝ :=
  fun i j => if i.val = j.val then sqrt ((k:ℝ)-j.val) else 0

noncomputable def ladderB (k : ℕ) : Matrix (Fin k) (Fin (k+1)) ℝ :=
  fun i j => if j.val = i.val+1 then sqrt ((i.val:ℝ)+1) else 0

noncomputable def lower (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if j.val = i.val+1 then sqrt ((k:ℝ)-j.val)*sqrt ((i.val:ℝ)+1) else 0

theorem ladder_BA (k : ℕ) : ladderB k * ladderA k = lower k := by
  ext i j
  simp only [Matrix.mul_apply, ladderA, ladderB, lower]
  rw [Finset.sum_eq_single i.succ]
  · simp only [Fin.val_succ, if_pos rfl]
    by_cases h : j.val = i.val+1
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]
  · intro l hl hn
    have hh : l.val ≠ i.val+1 := by
      intro he
      exact hn (Fin.ext he)
    simp [hh]
  · simp

theorem ladder_AB (k : ℕ) : ladderA k * ladderB k = lower (k+1) := by
  ext i j
  simp only [Matrix.mul_apply, ladderA, ladderB, lower]
  by_cases hi : i.val < k
  · let l : Fin k := ⟨i.val,hi⟩
    rw [Finset.sum_eq_single l]
    · simp only [l, if_pos rfl]
      by_cases hh : j.val = i.val+1
      · simp only [hh, if_pos, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      · simp [hh]
    · intro b hb hne
      have hn : i.val ≠ b.val := by
        intro he
        exact hne (Fin.ext he.symm)
      simp [hn]
    · simp
  · have hlast : i.val = k := by omega
    rw [Finset.sum_eq_zero]
    · have hn : j.val ≠ i.val+1 := by omega
      simp [hn]
    · intro b hb
      have hn : i.val ≠ b.val := by omega
      simp [hn]

theorem ladder_AtA (k : ℕ) : (ladderA k)ᵀ * ladderA k =
    diagonal (fun i : Fin k => (k:ℝ)-i.val) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ladderA, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i.castSucc]
  · simp only [Fin.val_castSucc, if_pos rfl]
    by_cases hh : i=j
    · subst j
      simp only [if_true]; rw [← pow_two, Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt i.isLt)))]
    · have hn : i.val ≠ j.val := fun he => hh (Fin.ext he)
      simp [hh, hn]
  · intro l hl hn
    have hh : l.val ≠ i.val := fun he => hn (Fin.ext he)
    simp [hh]
  · simp

theorem ladder_BBt (k : ℕ) : ladderB k * (ladderB k)ᵀ =
    diagonal (fun i : Fin k => (i.val:ℝ)+1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ladderB, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i.succ]
  · simp only [Fin.val_succ, if_pos rfl]
    by_cases hh : i=j
    · subst j
      simp only [if_true]; rw [← pow_two, Real.sq_sqrt (by positivity)]
    · have hn : i.val ≠ j.val := fun he => hh (Fin.ext he)
      simp [hh, hn]
  · intro l hl hn
    have hh : l.val ≠ i.val+1 := fun he => hn (Fin.ext he)
    simp [hh]
  · simp

theorem ladder_AAt (k : ℕ) : ladderA k * (ladderA k)ᵀ =
    diagonal (fun i : Fin (k+1) => (k:ℝ)-i.val) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ladderA, Matrix.diagonal_apply]
  by_cases hi : i.val < k
  · let l : Fin k := ⟨i.val,hi⟩
    rw [Finset.sum_eq_single l]
    · simp only [l, if_pos rfl]
      by_cases hh : i=j
      · subst j
        simp only [if_true]; rw [← pow_two, Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt hi)))]
      · have hn : j.val ≠ i.val := fun he => hh (Fin.ext he.symm)
        simp [hh,hn]
    · intro b hb hne
      have hn : i.val ≠ b.val := fun he => hne (Fin.ext he.symm)
      simp [hn]
    · simp
  · have hlast : i.val = k := by omega
    rw [Finset.sum_eq_zero]
    · simp [hlast]
    · intro b hb
      have hn : i.val ≠ b.val := by omega
      simp [hn]

theorem ladder_BtB (k : ℕ) : (ladderB k)ᵀ * ladderB k =
    diagonal (fun i : Fin (k+1) => (i.val:ℝ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ladderB, Matrix.diagonal_apply]
  by_cases hi : i.val = 0
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro b hb
      have hn : i.val ≠ b.val+1 := by omega
      simp [hn]
  · let l : Fin k := ⟨i.val-1, by omega⟩
    have hl : l.val+1=i.val := by dsimp [l]; omega
    rw [Finset.sum_eq_single l]
    · rw [if_pos hl.symm]
      by_cases hh : i=j
      · subst j
        rw [if_pos hl.symm, if_pos rfl, ← pow_two, Real.sq_sqrt (by positivity)]
        exact_mod_cast hl
      · have hn : j.val ≠ l.val+1 := by
          rw [hl]
          exact fun he => hh (Fin.ext he.symm)
        simp [hh,hn]
    · intro b hb hne
      have hn : i.val ≠ b.val+1 := by
        intro he
        exact hne (Fin.ext (by omega))
      simp [hn]
    · simp

#print axioms ladder_AB
#print axioms ladder_BtB
end AdS5CFT4.Localization.WallHiggs
