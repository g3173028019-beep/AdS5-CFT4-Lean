import AdS5CFT4.Localization.WallHiggsRegularReal

/-! The nonzero regular nilpotent representative satisfies both actual
complex and real gauge moment maps. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Real

noncomputable def ladderQuiver : Quiver :=
  ⟨fun k => (ladderA k).map Complex.ofRealHom, fun k => (ladderB k).map Complex.ofRealHom⟩

theorem real_moment (k : ℕ) :
    moment ladderQuiver k = (lower k).map Complex.ofRealHom := by
  cases k with
  | zero => ext i; exact Fin.elim0 i
  | succ k =>
    change (ladderA k).map Complex.ofRealHom * (ladderB k).map Complex.ofRealHom = _
    rw [← Matrix.map_mul (f := Complex.ofRealHom), ladder_AB]

theorem ladder_flat (N : ℕ) : flat ladderQuiver N := by
  intro k hk
  rw [real_moment]
  change (ladderB k).map Complex.ofRealHom * (ladderA k).map Complex.ofRealHom = _
  rw [← Matrix.map_mul (f := Complex.ofRealHom), ladder_BA]

def realFlat (Q : Quiver) (N : ℕ) : Prop :=
  ∀ k : ℕ, k+1 < N →
    Q.up k * (Q.up k)ᴴ - (Q.down k)ᴴ * Q.down k -
      (Q.up (k+1))ᴴ * Q.up (k+1) + Q.down (k+1) * (Q.down (k+1))ᴴ = 0

theorem ladder_Dreal (k : ℕ) :
    ladderA k * (ladderA k)ᵀ - (ladderB k)ᵀ * ladderB k -
      (ladderA (k+1))ᵀ * ladderA (k+1) + ladderB (k+1) * (ladderB (k+1))ᵀ = 0 := by
  rw [ladder_AAt, ladder_BtB, ladder_AtA, ladder_BBt]
  ext i j
  by_cases h : i=j
  · subst j
    simp
    ring
  · simp [Matrix.diagonal_apply,h]

theorem conjTranspose_real {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]

theorem ladder_dflat (N : ℕ) : realFlat ladderQuiver N := by
  intro k hk
  change (ladderA k).map Complex.ofRealHom * ((ladderA k).map Complex.ofRealHom)ᴴ -
      ((ladderB k).map Complex.ofRealHom)ᴴ * (ladderB k).map Complex.ofRealHom -
      ((ladderA (k+1)).map Complex.ofRealHom)ᴴ * (ladderA (k+1)).map Complex.ofRealHom +
      (ladderB (k+1)).map Complex.ofRealHom * ((ladderB (k+1)).map Complex.ofRealHom)ᴴ = 0
  simp only [conjTranspose_real]
  have H := congrArg (Complex.ofRealHom.mapMatrix (m := Fin (k+1))) (ladder_Dreal k)
  simpa only [map_sub,map_add,map_mul,map_zero,RingHom.mapMatrix_apply,Matrix.map_mul] using H

end AdS5CFT4.Localization.WallHiggs
