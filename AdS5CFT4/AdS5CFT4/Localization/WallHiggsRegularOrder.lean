import AdS5CFT4.Localization.WallHiggsRegularOrbit

/-! Maximal nilpotency index of the actual D-flat representative.
This is a nontrivial regular nilpotent vacuum, not the origin. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Real

theorem lower_path_positive (N r : ℕ) (i j : Fin N)
    (h : j.val = i.val+r) : 0 < ((lower N)^r) i j := by
  induction r generalizing i j with
  | zero =>
    have hij : i=j := Fin.ext (by omega)
    subst j
    simp
  | succ r ih =>
    have hi : i.val+1 < N := by omega
    let l : Fin N := ⟨i.val+1,hi⟩
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single l]
    · have hl : j.val = l.val+r := by dsimp [l]; omega
      apply mul_pos _ (ih l j hl)
      unfold lower
      rw [if_pos rfl]
      apply mul_pos (Real.sqrt_pos.mpr _) (Real.sqrt_pos.mpr (by positivity))
      apply sub_pos.mpr
      exact_mod_cast hi
    · intro b hb hne
      have hn : b.val ≠ i.val+1 := fun he => hne (Fin.ext he)
      simp [lower,hn]
    · simp

theorem regular_real_last (n : ℕ) :
    0 < ((lower (n+1))^n) (0 : Fin (n+1)) (Fin.last n) := by
  apply lower_path_positive
  simp

theorem regular_complex_last (n : ℕ) :
    (moment ladderQuiver (n+1))^n ≠ 0 := by
  rw [real_moment]
  intro h
  have H : ((lower (n+1))^n).map Complex.ofRealHom = 0 := by
    rw [Matrix.map_pow]
    exact h
  have H0 := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ =>
    M (0 : Fin (n+1)) (Fin.last n)) H
  have H1 : (((lower (n+1))^n) (0 : Fin (n+1)) (Fin.last n) : ℂ) = 0 := H0
  exact (regular_real_last n).ne' (Complex.ofReal_eq_zero.mp H1)

theorem regular_DF_vacuum (n : ℕ) :
    ∃ Q : Quiver, flat Q (n+1) ∧ realFlat Q (n+1) ∧
      (moment Q (n+1))^(n+1)=0 ∧ (moment Q (n+1))^n≠0 :=
  ⟨ladderQuiver,ladder_flat _,ladder_dflat _,
    nilpotent_flavor _ _ (ladder_flat _),regular_complex_last _⟩

#print axioms regular_DF_vacuum
end AdS5CFT4.Localization.WallHiggs
