import AdS5CFT4.Perturbative.SL2OccupationMatrix
/-! Actual one-loop noncompact raising intertwiner. The
matrix coefficients for collinear j=1/2 follow from the
divided-derivative letter: K_+ x^j=(j+1)x^(j+1).
We check every entry, at arbitrary total occupation n,
including boundary rows, rather than asserting SL(2)
invariance or relying on fixed-spin numerics. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset

theorem harmonic_step_real(n:ℕ):(harmonic (n+1):ℝ)=(harmonic n:ℝ)+1/(n+1:ℝ):=by
  rw [harmonic_succ];push_cast;rw [one_div]

/-- Columns of the actual raising matrix in adjacent degrees. -/
def raise(n:ℕ):Matrix (Fin (n+2)) (Fin (n+1)) ℝ:=fun i j=>
    (if i.val=j.val then ((n:ℝ)-j.val+1) else 0)+
    (if i.val=j.val+1 then ((j.val:ℝ)+1) else 0)

theorem raise_entry(n i j:ℕ)(J:j≤n)(I:i≤n+1):
    h (n+1) i j*((n:ℝ)-j+1)+h (n+1) i (j+1)*((j:ℝ)+1)=
    ((n:ℝ)+1-i)*h n i j+(i:ℝ)*h n (i-1) j:=by
  rcases lt_trichotomy i j with L|E|R
  · rw [h_left _ _ _ L,h_left _ _ _ (by omega:i<j+1),h_left n _ _ L,
      h_left n _ _ (by omega:i-1<j)]
    push_cast
    by_cases Z:i=0
    · subst i
      norm_num
      have J0:(j:ℝ)≠0:=by exact_mod_cast (show j≠0 by omega)
      field_simp [J0] <;> ring
    · rw [Nat.cast_sub (by omega:i≥1)]
      push_cast
      have A:(j:ℝ)-i≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast L.ne')
      have B:(j:ℝ)+1-i≠0:=by
        have Lr:(i:ℝ)<j:=by exact_mod_cast L
        linarith
      have C:(j:ℝ)-(i-1)≠0:=by
        have Lr:(i:ℝ)<j:=by exact_mod_cast L
        linarith
      field_simp [A,B,C] <;> ring
  · subst i
    rw [h_diag,h_left _ _ _ (by omega:j<j+1),h_diag]
    rw [show n+1-j=n-j+1 by omega,harmonic_step_real]
    rw [Nat.cast_sub J]
    push_cast
    by_cases Z:j=0
    · subst j
      norm_num
      field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring
    · rw [h_left n _ _ (by omega:j-1<j),Nat.cast_sub (by omega:j≥1)]
      push_cast
      have A:(n:ℝ)-j+1≠0:=by
        have Jr:(j:ℝ)≤n:=by exact_mod_cast J
        linarith
      field_simp [A] <;> ring
  · by_cases E:i=j+1
    · subst i
      rw [h_right _ _ _ (by omega:j<j+1),h_diag,h_right n _ _ (by omega:j<j+1)]
      rw [show j+1-1=j by omega,h_diag,show n+1-(j+1)=n-j by omega,
        harmonic_step_real j]
      push_cast
      have A:(j:ℝ)+1≠0:=by positivity
      field_simp [A] <;> ring
    · rw [h_right _ _ _ R,h_right _ _ _ (by omega : j+1 < i),h_right n _ _ R,
        h_right n _ _ (by omega : j < i-1)]
      rw [Nat.cast_sub (by omega:i≥1)]
      push_cast
      have A:(i:ℝ)-j≠0:=sub_ne_zero.mpr (by exact_mod_cast R.ne')
      have B:(i:ℝ)-(j+1)≠0:=by
        have Rr:(j:ℝ)+1 < i:=by exact_mod_cast (show j+1 < i by omega)
        linarith
      have C:(i:ℝ)-1-j≠0:=by
        have Rr:(j:ℝ)+1 < i:=by exact_mod_cast (show j+1 < i by omega)
        linarith
      field_simp [A,B,C] <;> ring

#print axioms raise_entry
end AdS5CFT4.Perturbative.SL2
