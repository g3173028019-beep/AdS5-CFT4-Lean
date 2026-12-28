import AdS5CFT4.SUSY.OnShell
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-! # Physical helicity sectors and their R symmetry

We realize the helicity `1 - k/2` components as degree-k exterior powers of the
fundamental complex four. R transformations act by the *actual* exterior action;
supercharge covariance is checked on every state, including for annihilation.
The complex dimension of the degree-two sector counts six one-particle scalar
polarizations; it does not by itself impose the field reality condition.
-/
noncomputable section
namespace AdS5CFT4.SUSY
open scoped Matrix

abbrev HelicitySector (k : ℕ) := ⋀[ℂ]^k RVector
def oneParticleBasis := (Pi.basisFun ℂ (Fin 4)).ExteriorAlgebra

theorem total_states : Module.finrank ℂ Multiplet = 16 := by
  rw [Module.finrank_eq_card_basis oneParticleBasis]
  simp

theorem helicityMultiplicity (k : ℕ) :
    Module.finrank ℂ (HelicitySector k) = Nat.choose 4 k := by
  simp [HelicitySector, RVector]

/-- The independent gluon, gaugino, scalar, CPT-gaugino, gluon helicity counts.
There are no higher components. -/
theorem onShellContent :
    Module.finrank ℂ (HelicitySector 0) = 1 ∧
    Module.finrank ℂ (HelicitySector 1) = 4 ∧
    Module.finrank ℂ (HelicitySector 2) = 6 ∧
    Module.finrank ℂ (HelicitySector 3) = 4 ∧
    Module.finrank ℂ (HelicitySector 4) = 1 ∧
    ∀ k > 4, Module.finrank ℂ (HelicitySector k) = 0 := by
  simp only [helicityMultiplicity]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ hk ↦ Nat.choose_eq_zero_of_lt hk⟩

/-- The algebra automorphism below acts by exterior powers on each helicity
sector, so the uncontracted supercharge index transforms in the four. -/
def flavorMap (f : RVector →ₗ[ℂ] RVector) : Multiplet →ₐ[ℂ] Multiplet :=
  ExteriorAlgebra.map f

theorem flavor_wedge (f : RVector →ₗ[ℂ] RVector) (v : RVector) (Ψ : Multiplet) :
    flavorMap f (wedge v Ψ) = wedge (f v) (flavorMap f Ψ) := by
  simp [flavorMap, wedge]

/-- Contraction is natural for pullback of the dual, including noninvertible f. -/
theorem flavor_insert (f : RVector →ₗ[ℂ] RVector) (g : Module.Dual ℂ RVector) (Ψ : Multiplet) :
    insert g (flavorMap f Ψ) = flavorMap f (insert (g.comp f) Ψ) := by
  induction Ψ using CliffordAlgebra.left_induction with
  | algebraMap r => simp [insert]
  | add _ _ ha hb => simp [map_add, ha, hb]
  | ι_mul y v h =>
    change insert g (flavorMap f (wedge v y)) = flavorMap f (insert (g.comp f) (wedge v y))
    rw [flavor_wedge]
    simp only [insert, wedge, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      flavorMap, ExteriorAlgebra.map_apply_ι, LinearMap.comp_apply] at h ⊢
    rw [h]

abbrev RGroup := Matrix.specialUnitaryGroup (Fin 4) ℂ
def rFundamental (U : RGroup) : RVector →ₗ[ℂ] RVector :=
  (U : Matrix (Fin 4) (Fin 4) ℂ).mulVecLin

def rotate (U : RGroup) : Multiplet →ₐ[ℂ] Multiplet := flavorMap (rFundamental U)

theorem fundamental_mul (U V : RGroup) :
    rFundamental (U * V) = (rFundamental U).comp (rFundamental V) := by
  apply LinearMap.ext; intro w
  exact (Matrix.mulVec_mulVec w _ _).symm

theorem rotate_mul (U V : RGroup) (Ψ : Multiplet) :
    rotate (U * V) Ψ = rotate U (rotate V Ψ) := by
  change ExteriorAlgebra.map (rFundamental (U * V)) Ψ = _
  rw [fundamental_mul, ← ExteriorAlgebra.map_comp_map]; rfl

theorem rotate_one (Ψ : Multiplet) : rotate 1 Ψ = Ψ := by
  have h : rFundamental 1 = LinearMap.id := by
    apply LinearMap.ext; intro v
    change (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v = v
    exact Matrix.one_mulVec _
  simp [rotate, h, flavorMap]

theorem rotate_invertible (U : RGroup) (Ψ : Multiplet) : rotate U⁻¹ (rotate U Ψ) = Ψ := by
  rw [← rotate_mul, inv_mul_cancel, rotate_one]

theorem rotate_q (U : RGroup) (u : Weyl) (α : Fin 2) (a : Fin 4) (Ψ : Multiplet) :
    rotate U (q u α a Ψ) = u α • wedge (rFundamental U (rBasis a)) (rotate U Ψ) := by
  simp [q, rotate, flavor_wedge]

/-- Dual gaugino polarization transforms contragrediently. -/
theorem rotate_qbar_pullback (U : RGroup) (v : Weyl) (d : Fin 2) (b : Fin 4) (Ψ : Multiplet) :
    qbar v d b (rotate U Ψ) =
      rotate U (v d • insert ((rCovector b).comp (rFundamental U)) Ψ) := by
  simp [qbar, rotate, flavor_insert]

def rExterior (U : RGroup) (k : ℕ) : HelicitySector k →ₗ[ℂ] HelicitySector k :=
  exteriorPower.map k (rFundamental U)

/-- The six scalar polarizations specifically transform with the antisymmetric
two-index law, not as a merely six-element label set. -/
theorem scalar_two_index (U : RGroup) (v : Fin 2 → RVector) :
    rExterior U 2 (exteriorPower.ιMulti ℂ 2 v) =
      exteriorPower.ιMulti ℂ 2 (rFundamental U ∘ v) := by
  simp [rExterior]

#print axioms onShellContent
#print axioms rotate_q
#print axioms rotate_qbar_pullback
#print axioms scalar_two_index
end AdS5CFT4.SUSY
