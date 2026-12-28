import AdS5CFT4.Moduli.Potential
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! A single honest U(N) matrix diagonalizes all six scalars of a vacuum,
with real joint eigenvalue six-vectors. A determinant matching argument
recovers the *same permutation* for all six coordinates, including
degenerate joint spectra. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix Module.End
open scoped BigOperators Matrix

abbrev Positions (N : ℕ) := Fin N → Fin 6 → ℝ

def diagonalScalars {N : ℕ} (x : Positions N) : Scalars N :=
  fun I ↦ diagonal fun a ↦ (x a I : ℂ)

/-- Intertwining by a unitary is equivalent to unitary conjugacy; this
form is convenient even if several full six-vector eigenvalues coincide. -/
def GaugeEquivalent {N : ℕ} (X Y : Scalars N) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ I, X I * U.val = U.val * Y I

theorem simultaneous_real_spectrum {N : ℕ} {X : Scalars N}
    (hX : HermitianScalars X) (hc : ∀ I J, Commute (X I) (X J)) :
    ∃ x : Positions N, GaugeEquivalent X (diagonalScalars x) := by
  classical
  let E := EuclideanSpace ℂ (Fin N)
  let T : Fin 6 → Module.End ℂ E := fun I ↦ (X I).toEuclideanLin
  have hs : ∀ I, (T I).IsSymmetric := fun I ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr (hX I)
  have hC : Pairwise (fun I J ↦ Commute (T I) (T J)) := by
    intro I J _
    change T I ∘ₗ T J = T J ∘ₗ T I
    simpa only [T, Matrix.toLpLin_mul_same] using
      congrArg (fun A : Color N ↦ Matrix.toLpLin 2 2 A) (hc I J).eq
  let V (χ : Fin 6 → ℂ) : Submodule ℂ E := ⨅ I, eigenspace (T I) (χ I)
  have hO : OrthogonalFamily ℂ (fun χ ↦ V χ) fun χ ↦ (V χ).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  have hD : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs hC
  have hn : Module.finrank ℂ E = N := by simp [E]
  let S := {χ | V χ ≠ ⊥}
  have hS : S.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hD.submodule_iSupIndep
  letI : Fintype S := hS.fintype
  have hD' : DirectSum.IsInternal (fun χ : S ↦ V χ.val) := DirectSum.isInternal_ne_bot_iff.mpr hD
  have hO' : OrthogonalFamily ℂ (fun χ : S ↦ V χ.val) fun χ ↦ (V χ.val).subtypeₗᵢ :=
    hO.comp Subtype.coe_injective
  let B := hD'.subordinateOrthonormalBasis hn hO'
  let χ : Fin N → Fin 6 → ℂ := fun a ↦ (hD'.subordinateOrthonormalBasisIndex hn a hO').val
  have hEV (a : Fin N) (I : Fin 6) : HasEigenvector (T I) (χ a I) (B a) := by
    have hv : B a ∈ V (χ a) := hD'.subordinateOrthonormalBasis_subordinate hn a hO'
    exact ⟨(Submodule.mem_iInf _).mp hv I, B.toBasis.ne_zero a⟩
  let U : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix B.toBasis,
      (EuclideanSpace.basisFun (Fin N) ℂ).toMatrix_orthonormalBasis_mem_unitary B⟩
  refine ⟨fun a I ↦ (χ a I).re, U, fun I ↦ Matrix.ext fun a b ↦ ?_⟩
  have hreal : ((χ b I).re : ℂ) = χ b I :=
    Complex.conj_eq_iff_re.mp ((hs I).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector (hEV b I)))
  have hv := congrArg (fun v : E ↦ v a) (mem_eigenspace_iff.mp (hEV b I).1)
  rw [diagonalScalars, Matrix.mul_diagonal, hreal, mul_comm]
  exact hv

theorem scalarVacuum_diagonalizable {N : ℕ} {X : Scalars N} (hX : HermitianScalars X)
    {g : ℝ} (hg : g ≠ 0) (h0 : scalarPotential g X = 0) :
    ∃ x : Positions N, GaugeEquivalent X (diagonalScalars x) :=
  simultaneous_real_spectrum hX ((scalarPotential_zero_iff hg hX).mp h0)

theorem ordered_positions_gauge_iff {N : ℕ} (x y : Positions N) :
    GaugeEquivalent (diagonalScalars x) (diagonalScalars y) ↔
      ∃ σ : Equiv.Perm (Fin N), ∀ b, x (σ b) = y b := by
  classical
  constructor
  · rintro ⟨U, hU⟩
    have hdet : U.val.det ≠ 0 := (Matrix.UnitaryGroup.det_isUnit U).ne_zero
    have hmatching : ∃ σ : Equiv.Perm (Fin N), ∀ b, U.val (σ b) b ≠ 0 := by
      by_contra! no
      apply hdet
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero
      intro σ _
      obtain ⟨b, hb⟩ := no σ
      rw [Finset.prod_eq_zero (f := fun i ↦ U.val (σ i) i) (Finset.mem_univ b) hb, smul_zero]
    obtain ⟨σ, hz⟩ := hmatching
    refine ⟨σ, fun b ↦ funext fun I ↦ ?_⟩
    have h := congrArg (fun A : Color N ↦ A (σ b) b) (hU I)
    simp only [diagonalScalars, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    rw [mul_comm (U.val (σ b) b)] at h
    exact_mod_cast mul_right_cancel₀ (hz b) h
  · rintro ⟨σ, hσ⟩
    let P : Matrix.unitaryGroup (Fin N) ℂ := ⟨(σ⁻¹).permMatrix ℂ, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
      simp⟩
    refine ⟨P, fun I ↦ Matrix.ext fun a b ↦ ?_⟩
    change ((diagonalScalars x I) * ((σ⁻¹).permMatrix ℂ)) a b =
      (((σ⁻¹).permMatrix ℂ) * diagonalScalars y I) a b
    simp only [diagonalScalars, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases e : σ.symm a = b
    · subst b
      have h := congrFun (hσ (σ.symm a)) I
      simp only [Equiv.apply_symm_apply] at h
      simp [h, mul_comm]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply, Equiv.Perm.inv_def, e]

/-- Tracelessness removes precisely the center-of-mass six-vector, not
one scalar eigenvalue at a time. -/
theorem diagonal_traceless_iff {N : ℕ} (x : Positions N) :
    (∀ I, (diagonalScalars x I).trace = 0) ↔ ∀ I, ∑ a, x a I = 0 := by
  simp [diagonalScalars, ← Complex.ofReal_sum]

#print axioms scalarVacuum_diagonalizable
#print axioms ordered_positions_gauge_iff
end AdS5CFT4.Moduli
