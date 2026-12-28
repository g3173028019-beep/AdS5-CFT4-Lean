import AdS5CFT4.Localization.WallHiggsFIDiagonal

/-! A true diagonal representative for every complex FI deformation,
satisfying all complex gauge equations and the zero-real-FI gauge equations. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

noncomputable def fiQuiver (ζ : ℕ → ℂ) : Quiver :=
  ⟨fun k => diagonalInc k (fun i => balancedA (cumulative ζ (k+1) i.val)),
   fun k => diagonalOut k (fun i => balancedB (cumulative ζ (k+1) i.val))⟩

theorem fiQuiver_moment (ζ : ℕ → ℂ) (k : ℕ) :
    moment (fiQuiver ζ) k = diagonal (fun i : Fin k => cumulative ζ k i.val) := by
  cases k with
  | zero => ext i; exact Fin.elim0 i
  | succ k =>
    change diagonalInc k _ * diagonalOut k _ = _
    rw [diag_forward]
    congr 1
    funext i
    by_cases hi : i.val < k
    · simp [pad, hi, balanced_mul]
    · have hh : i.val = k := by omega
      simp [pad,hi,hh]

theorem fiQuiver_complex (ζ : ℕ → ℂ) (N : ℕ) : fiFlat (fiQuiver ζ) ζ N := by
  intro k hk
  rw [fiQuiver_moment]
  change diagonalOut k _ * diagonalInc k _ = _
  rw [diag_reverse]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.scalar_apply]
    rw [mul_comm, balanced_mul, cumulative_succ ζ i.isLt]
  · simp [Matrix.diagonal_apply,h,Matrix.scalar]

theorem fiQuiver_real_outgoing (ζ : ℕ → ℂ) (k : ℕ) :
    (fiQuiver ζ).up k * ((fiQuiver ζ).up k)ᴴ =
      ((fiQuiver ζ).down k)ᴴ * (fiQuiver ζ).down k := by
  unfold fiQuiver
  rw [inc_adjoint, out_adjoint, diag_forward,diag_forward]
  congr 1
  funext i
  unfold pad
  split_ifs with hi
  · simpa only [mul_comm] using balanced_star (cumulative ζ (k+1) i.val)
  · rfl

theorem fiQuiver_real_incoming (ζ : ℕ → ℂ) (k : ℕ) :
    ((fiQuiver ζ).up k)ᴴ * (fiQuiver ζ).up k =
      (fiQuiver ζ).down k * ((fiQuiver ζ).down k)ᴴ := by
  unfold fiQuiver
  rw [inc_adjoint, out_adjoint, diag_reverse,diag_reverse]
  congr 1
  funext i
  exact balanced_star _

theorem fiQuiver_DF (ζ : ℕ → ℂ) (N : ℕ) :
    fiFlat (fiQuiver ζ) ζ N ∧ realFlat (fiQuiver ζ) N := by
  refine ⟨fiQuiver_complex ζ N,?_⟩
  intro k hk
  rw [fiQuiver_real_outgoing, fiQuiver_real_incoming]
  abel

theorem all_FI_diagonal_vacuum (ζ : ℕ → ℂ) (N : ℕ) :
    ∃ Q : Quiver, fiFlat Q ζ N ∧ realFlat Q N ∧
      moment Q N = diagonal (fun i : Fin N => cumulative ζ N i.val) :=
  ⟨fiQuiver ζ,(fiQuiver_DF ζ N).1,(fiQuiver_DF ζ N).2,fiQuiver_moment ζ N⟩

#print axioms all_FI_diagonal_vacuum
end AdS5CFT4.Localization.WallHiggs
