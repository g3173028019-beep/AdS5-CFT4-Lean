import AdS5CFT4.Localization.WallHiggsMoment

/-! An explicit full standard flag realizes every strictly upper triangular
flavor matrix by genuine bifundamental hypermultiplet arrows. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

def inc (k : ℕ) : Matrix (Fin (k+1)) (Fin k) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

def restrictArrow (T : ℕ → ℕ → ℂ) (k : ℕ) :
    Matrix (Fin k) (Fin (k+1)) ℂ :=
  fun i j => T i.val j.val

def sectionQuiver (T : ℕ → ℕ → ℂ) : Quiver :=
  ⟨inc, restrictArrow T⟩

def trunc (T : ℕ → ℕ → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => T i.val j.val

theorem backward_product (T : ℕ → ℕ → ℂ) (k : ℕ) :
    restrictArrow T k * inc k = trunc T k := by
  ext i j
  simp only [Matrix.mul_apply, inc, restrictArrow, trunc]
  rw [Finset.sum_eq_single j.castSucc]
  · simp
  · intro l hl hne
    have hn : l.val ≠ j.val := by
      intro hh
      apply hne
      exact Fin.ext hh
    simp [hn]
  · simp

theorem forward_product (T : ℕ → ℕ → ℂ) (h : ∀ i j, j ≤ i → T i j = 0)
    (k : ℕ) : inc k * restrictArrow T k = trunc T (k+1) := by
  ext i j
  simp only [Matrix.mul_apply, inc, restrictArrow, trunc]
  by_cases hi : i.val < k
  · let l : Fin k := ⟨i.val,hi⟩
    rw [Finset.sum_eq_single l]
    · simp [l]
    · intro b hb hne
      have hn : i.val ≠ b.val := by
        intro hh
        apply hne
        exact Fin.ext hh.symm
      simp [hn]
    · simp
  · have hlast : i.val = k := by omega
    rw [Finset.sum_eq_zero]
    · exact (h _ _ (by omega)).symm
    · intro b hb
      have hn : i.val ≠ b.val := by omega
      simp [hn]

theorem section_moment (T : ℕ → ℕ → ℂ) (h : ∀ i j, j ≤ i → T i j = 0)
    (k : ℕ) : moment (sectionQuiver T) k = trunc T k := by
  cases k with
  | zero => ext i; exact Fin.elim0 i
  | succ k => exact forward_product T h k

theorem section_flat (T : ℕ → ℕ → ℂ) (h : ∀ i j, j ≤ i → T i j = 0)
    (N : ℕ) : flat (sectionQuiver T) N := by
  intro k hk
  rw [section_moment T h k]
  exact backward_product T k

def extendFinite {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : ℕ) : ℂ :=
  if hi : i < N then if hj : j < N then M ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem strict_flag_converse {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ i j, j ≤ i → M i j = 0) :
    ∃ Q : Quiver, flat Q N ∧ moment Q N = M := by
  have hs : ∀ i j, j ≤ i → extendFinite M i j = 0 := by
    intro i j hj
    unfold extendFinite
    split_ifs with hi hj'
    · exact h _ _ hj
    all_goals rfl
  refine ⟨sectionQuiver (extendFinite M), section_flat _ hs _, ?_⟩
  rw [section_moment _ hs]
  ext i j
  simp [trunc, extendFinite, i.isLt, j.isLt]

#print axioms strict_flag_converse
end AdS5CFT4.Localization.WallHiggs
