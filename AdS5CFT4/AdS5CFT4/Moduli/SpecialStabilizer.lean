import AdS5CFT4.Moduli.EnhancedGroup
import Mathlib.LinearAlgebra.Matrix.Block

/-! The determinant-one constraint for a Coulomb centralizer involves
the **product** of the block determinants, not one SU constraint per
cluster. This distinguishes S(∏U(mₚ)) from ∏SU(mₚ). -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped Matrix BigOperators

section Blocks
variable {N : ℕ} {κ : Type*} [Fintype κ] [LinearOrder κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable (e : (Σ k, ι k) ≃ Fin N)

def firstFiber (k : κ) : ι k ≃ {z : Σ k, ι k // z.1 = k} where
  toFun i := ⟨⟨k,i⟩,rfl⟩
  invFun z := cast (congrArg ι z.prop) z.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨l,i⟩,h⟩; cases h; rfl

theorem diagonalBlock_det (B : ∀ k, Matrix (ι k) (ι k) ℂ) (k : κ) :
    ((Matrix.blockDiagonal' B).toSquareBlock Sigma.fst k).det = (B k).det := by
  let f := firstFiber ι k
  have he : ((Matrix.blockDiagonal' B).toSquareBlock Sigma.fst k).submatrix f f = B k := by
    ext i j
    exact Matrix.blockDiagonal'_apply_eq B k i j
  rw [← he,Matrix.det_submatrix_equiv_self]

/-- All labels are inhabited multiplicity spaces, as they are when
κ is the actual distinct joint spectrum. The order on κ is used only
inside the determinant proof; the formula is permutation invariant. -/
theorem determinant_packed_blocks [∀ k, Nonempty (ι k)] (B : ∀ k, Matrix (ι k) (ι k) ℂ) :
    (packColor ι e B).det = ∏ k, (B k).det := by
  rw [packColor,Matrix.det_reindex_self, (Matrix.blockTriangular_blockDiagonal' B).det]
  have h : Finset.univ.image (@Sigma.fst κ ι) = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨k,Classical.choice inferInstance⟩,rfl⟩
  simp only [h,diagonalBlock_det]

theorem special_stabilizer_iff [∀ k, Nonempty (ι k)] (x : Positions N) (v : κ → RealSix)
    (hv : Function.Injective v) (sites : ∀ (k : κ) (i : ι k), x (e ⟨k,i⟩) = v k)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((∀ I, Commute (diagonalScalars x I) U.val) ∧ U.val.det = 1) ↔
      ∃ G : ∀ k, Matrix.unitaryGroup (ι k) ℂ,
        (∏ k, (G k).val.det) = 1 ∧ unbrokenBlockMap ι e G = U := by
  constructor
  · rintro ⟨comm,det⟩
    obtain ⟨G,hG⟩ := (unbroken_range_iff ι e x v hv sites U).mpr comm
    refine ⟨G,?_,hG⟩
    rw [← hG] at det
    exact (determinant_packed_blocks ι e (fun k ↦ (G k).val)).symm.trans det
  · rintro ⟨G,hdet,rfl⟩
    exact ⟨(unbroken_range_iff ι e x v hv sites _).mp ⟨G,rfl⟩,
      (determinant_packed_blocks ι e (fun k ↦ (G k).val)).trans hdet⟩

end Blocks
#print axioms special_stabilizer_iff
end AdS5CFT4.Moduli
