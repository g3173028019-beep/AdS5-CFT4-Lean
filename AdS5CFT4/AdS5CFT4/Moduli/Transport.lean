import AdS5CFT4.Moduli.OrbitSpace
import AdS5CFT4.Moduli.RootSpectrum

/-! A common change of basis transports both a possibly nondiagonal vacuum
and *its physical perturbation*, not just the eigenvalues of the background.
Thus the classical mass formula holds for every Hermitian zero of the
original potential. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix Filter
open scoped BigOperators Matrix Topology

abbrev conjugator {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :=
  Unitary.conjStarAlgAut ℂ (Color N) U

def conjugateFields {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (X : Scalars N) : Scalars N :=
  fun I ↦ conjugator U (X I)

theorem trace_conjugator {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (A : Color N) :
    (conjugator U A).trace = A.trace := by
  rw [conjugator, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]

theorem hermitian_conjugateFields {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) {X : Scalars N}
    (hX : HermitianScalars X) : HermitianScalars (conjugateFields U X) := by
  intro I
  change star (conjugator U (X I)) = conjugator U (X I)
  rw [← map_star]
  exact congrArg (conjugator U) (hX I).eq

theorem scalarPotential_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (g : ℝ) (X : Scalars N) : scalarPotential g (conjugateFields U X) = scalarPotential g X := by
  unfold scalarPotential bracket
  simp only [conjugateFields, ← map_mul, ← map_sub, trace_conjugator]

def affineFields {N : ℕ} (X Y : Scalars N) (t : ℝ) : Scalars N :=
  fun I ↦ X I + (t : ℂ) • Y I

theorem conjugate_affine {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (X Y : Scalars N) (t : ℝ) :
    conjugateFields U (affineFields X Y t) =
      affineFields (conjugateFields U X) (conjugateFields U Y) t := by
  funext I
  simp only [conjugateFields, affineFields, map_add, map_smul]

/-- A diagonalizing conjugation provided by the original finite-rank
vacuum theorem rather than supplied by a caller. -/
theorem exists_physical_diagonal_frame {N : ℕ} {g : ℝ} (hg : g ≠ 0) (X : vacuum N g) :
    ∃ x : Positions N, ∃ W : Matrix.unitaryGroup (Fin N) ℂ,
      conjugateFields W X.val = diagonalScalars x := by
  obtain ⟨x,U,h⟩ := scalarVacuum_diagonalizable X.prop.1 hg X.prop.2
  refine ⟨x,star U,funext fun I ↦ ?_⟩
  change conjugator (star U) (X.val I) = _
  rw [conjugator, Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- For every vacuum, a *single* physical frame works for all Hermitian
perturbations. In that frame the t² coefficient is a sum over measured
color pairs and the longitudinal polarization is explicitly subtracted. -/
theorem all_vacua_mass_response {N : ℕ} {g : ℝ} (hg : g ≠ 0) (X : vacuum N g) :
    ∃ x : Positions N, ∃ W : Matrix.unitaryGroup (Fin N) ℂ,
      conjugateFields W X.val = diagonalScalars x ∧ ∀ Y : Scalars N, HermitianScalars Y →
      Tendsto (fun t : ℝ ↦ scalarPotential g (affineFields X.val Y t) / t^2) (𝓝[≠] 0)
        (𝓝 ((4*g^2)⁻¹ * ∑ a, ∑ b, 2*(massSq (displacement x a b) *
          rootNormSq (fun I ↦ conjugateFields W Y I a b) -
          Complex.normSq (longitudinal (displacement x a b)
            (fun I ↦ conjugateFields W Y I a b))))) := by
  obtain ⟨x,W,hW⟩ := exists_physical_diagonal_frame hg X
  refine ⟨x,W,hW,fun Y hY ↦ ?_⟩
  have eqf (t : ℝ) : scalarPotential g (affineFields X.val Y t) =
      scalarPotential g (shiftedScalars x (conjugateFields W Y) t) := by
    rw [← scalarPotential_conjugate W, conjugate_affine, hW]
    rfl
  have h := scalarPotential_quadratic_limit g x (hermitian_conjugateFields W hY)
  simpa only [eqf, quadraticCoefficient_roots, wedge_gram] using h

#print axioms scalarPotential_conjugate
#print axioms all_vacua_mass_response
end AdS5CFT4.Moduli
