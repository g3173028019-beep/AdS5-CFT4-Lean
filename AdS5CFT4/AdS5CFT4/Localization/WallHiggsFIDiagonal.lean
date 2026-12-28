import AdS5CFT4.Localization.WallHiggsCharacteristic
import AdS5CFT4.Localization.WallHiggsRegularOrbit

/-! Exact real-flat and complex-FI-flat solution for arbitrary complex FI
at zero real FI. Each pair of aligned diagonal rectangular arrows can
represent a prescribed complex product with equal Hermitian norm. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Real
open scoped ComplexConjugate

noncomputable def balancedA (c : ℂ) : ℂ := Real.sqrt ‖c‖

noncomputable def balancedB (c : ℂ) : ℂ :=
  if c=0 then 0 else c / balancedA c

theorem balancedA_nonneg (c : ℂ) : 0 ≤ (balancedA c).re := by simp [balancedA]

theorem balanced_mul (c : ℂ) : balancedA c * balancedB c = c := by
  by_cases hc : c=0
  · simp [hc, balancedB]
  · have ha : balancedA c ≠ 0 := by
      unfold balancedA
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr hc))
    simp only [balancedB, if_neg hc]; field_simp [ha]

theorem balanced_norm (c : ℂ) : ‖balancedB c‖=‖balancedA c‖ := by
  by_cases hc : c=0
  · simp [hc,balancedA,balancedB]
  have hp : 0 < Real.sqrt ‖c‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hc)
  simp only [balancedA, balancedB, if_neg hc, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp]
  apply (div_eq_iff hp.ne').mpr
  rw [← pow_two, Real.sq_sqrt (norm_nonneg c)]

theorem balanced_star (c : ℂ) :
    star (balancedA c)*balancedA c = balancedB c*star (balancedB c) := by
  apply Complex.ext
  · have h := congrArg (fun x : ℝ => x^2) (balanced_norm c)
    simp only [Complex.sq_norm] at h
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply] at h ⊢
    nlinarith
  · simp [Complex.mul_im]
    ring

def diagonalInc (k : ℕ) (a : Fin k → ℂ) : Matrix (Fin (k+1)) (Fin k) ℂ :=
  fun i j => if i.val=j.val then a j else 0

def diagonalOut (k : ℕ) (b : Fin k → ℂ) : Matrix (Fin k) (Fin (k+1)) ℂ :=
  (diagonalInc k b)ᵀ

def pad (k : ℕ) (a : Fin k → ℂ) (i : Fin (k+1)) : ℂ :=
  if h : i.val < k then a ⟨i.val,h⟩ else 0

theorem diag_reverse (k : ℕ) (a b : Fin k → ℂ) :
    diagonalOut k b * diagonalInc k a = diagonal (fun i => b i*a i) := by
  ext i j
  simp only [Matrix.mul_apply, diagonalOut, Matrix.transpose_apply, diagonalInc, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i.castSucc]
  · simp only [Fin.val_castSucc, ite_true]
    by_cases h : i=j
    · subst j; simp
    · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp [h,hn]
  · intro l hl hn
    have hh : l.val ≠ i.val := fun he => hn (Fin.ext he)
    simp [hh]
  · simp

theorem diag_forward (k : ℕ) (a b : Fin k → ℂ) :
    diagonalInc k a * diagonalOut k b = diagonal (pad k (fun i => a i*b i)) := by
  ext i j
  simp only [Matrix.mul_apply, diagonalOut, Matrix.transpose_apply, diagonalInc, Matrix.diagonal_apply]
  by_cases hi : i.val < k
  · let l : Fin k := ⟨i.val,hi⟩
    rw [Finset.sum_eq_single l]
    · simp only [l, ite_true]
      by_cases h : i=j
      · subst j; simp [pad,hi,l]
      · have hn : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
        simp [h,hn]
    · intro m hm hn
      have hh : i.val ≠ m.val := fun he => hn (Fin.ext he.symm)
      simp [hh]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [pad,hi]
    · intro m hm
      have hn : i.val ≠ m.val := by omega
      simp [hn]

theorem inc_adjoint (k : ℕ) (a : Fin k → ℂ) :
    (diagonalInc k a)ᴴ = diagonalOut k (fun i => star (a i)) := by
  ext i j
  simp [diagonalOut, diagonalInc, Matrix.conjTranspose_apply]

theorem out_adjoint (k : ℕ) (a : Fin k → ℂ) :
    (diagonalOut k a)ᴴ = diagonalInc k (fun i => star (a i)) := by
  ext i j
  simp [diagonalOut, diagonalInc, Matrix.conjTranspose_apply]

#print axioms balanced_star
#print axioms diag_forward
end AdS5CFT4.Localization.WallHiggs
