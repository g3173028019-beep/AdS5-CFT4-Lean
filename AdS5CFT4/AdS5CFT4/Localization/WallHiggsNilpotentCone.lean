import AdS5CFT4.Localization.WallHiggsFactor

/-! Actual set-theoretic image equality for complex F-flat quiver data.
No assertion about real D-flat representatives, scheme structure or the
quantum mirror is inferred from this equality. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

def appendArrow (Q : Quiver) (k : ℕ) (A : Matrix (Fin (k+1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (k+1)) ℂ) : Quiver :=
  ⟨Function.update Q.up k A, Function.update Q.down k B⟩

theorem append_low_moment (Q : Quiver) (k : ℕ) (A : Matrix (Fin (k+1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (k+1)) ℂ) {j : ℕ} (hj : j ≤ k) :
    moment (appendArrow Q k A B) j = moment Q j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp [moment, appendArrow, Function.update_of_ne (show j ≠ k by omega)]

theorem append_flat (Q : Quiver) (k : ℕ) (A : Matrix (Fin (k+1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (k+1)) ℂ)
    (h : flat Q k) (hBA : B*A = moment Q k) :
    flat (appendArrow Q k A B) (k+1) := by
  intro j hj
  rw [append_low_moment Q k A B (by omega)]
  by_cases he : j=k
  · subst j
    simpa [appendArrow] using hBA
  · simpa [appendArrow, Function.update_of_ne he] using h j (by omega)

theorem append_high_moment (Q : Quiver) (k : ℕ) (A : Matrix (Fin (k+1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (k+1)) ℂ) :
    moment (appendArrow Q k A B) (k+1) = A*B := by simp [moment, appendArrow]

theorem every_nilpotent (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ)
    (h : IsNilpotent M) :
    ∃ Q : Quiver, flat Q N ∧ moment Q N = M := by
  induction N with
  | zero =>
    refine ⟨⟨fun _ => 0, fun _ => 0⟩, ?_, ?_⟩
    · intro k hk; omega
    · ext i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨A,B,hAB,hBA⟩ := nilpotent_factor M h
    obtain ⟨Q,hQ,hM⟩ := ih (B*A) hBA
    refine ⟨appendArrow Q k A B, append_flat Q k A B hQ hM.symm, ?_⟩
    rw [append_high_moment, hAB]

theorem complex_image_iff (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsNilpotent M ↔ ∃ Q : Quiver, flat Q N ∧ moment Q N = M := by
  constructor
  · exact every_nilpotent N M
  · rintro ⟨Q,hQ,rfl⟩
    exact ⟨N, nilpotent_flavor Q N hQ⟩

#print axioms complex_image_iff
end AdS5CFT4.Localization.WallHiggs
