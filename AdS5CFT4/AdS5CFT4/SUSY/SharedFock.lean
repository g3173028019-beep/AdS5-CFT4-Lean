import AdS5CFT4.SUSY.RMultiplet
import AdS4CFT3.HopfClifford

/-! # A checked cross-project Fock bridge, not an identification of theories
The old 4/3 library independently multiplied four explicit fermionic Clifford
rotors on occupation wavefunctions. On this project's true N=4 exterior
supermultiplet, helicity rotations are defined by scaling each exterior
generator and the helicity +1 vacuum. The finite basis equivalence intertwines
the two actions. No ABJM projection or physical bulk Hopf circle is transferred.
-/
noncomputable section
namespace AdS5CFT4.SUSY
namespace SharedFock
open AdS4CFT3.HopfClifford

/-- Coefficients of the actual exterior basis identified with the archived four-oscillator model. -/
def coefficients : Multiplet ≃ₗ[ℂ] Spinor := oneParticleBasis.equivFun

/-- Active state phase; amplitude coefficients use the dual convention.
Every creation removes one unit of twice-helicity, and the positive-helicity
vacuum contributes two units. This formula does not use the archived weight. -/
def helicityPhase (g : Circle) : Multiplet →ₗ[ℂ] Multiplet :=
  (g : ℂ)^2 • (flavorMap ((g : ℂ)⁻¹ • LinearMap.id)).toLinearMap

private theorem rescale_wedge (z : ℂ) {k : ℕ} (v : Fin k → RVector) :
    flavorMap (z • LinearMap.id) (ExteriorAlgebra.ιMulti ℂ k v) =
      z^k • ExteriorAlgebra.ιMulti ℂ k v := by
  rw [flavorMap, ExteriorAlgebra.map_apply_ιMulti]
  change (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap (fun i ↦ z • v i) = z^k • (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, RingHom.id_apply] using
    ((ExteriorAlgebra.ιMulti ℂ k (M := RVector)).toMultilinearMap.map_smul_univ
      (fun _ ↦ z) v)

private theorem rescale_basis (z : ℂ) (s : State) :
    flavorMap (z • LinearMap.id) (oneParticleBasis s) = z^s.card • oneParticleBasis s := by
  unfold oneParticleBasis
  rw [ExteriorAlgebra.basis_apply]
  exact rescale_wedge _ _

theorem helicityPhase_basis (g : Circle) (s : State) :
    helicityPhase g (oneParticleBasis s) = (g : ℂ)^(2 - (s.card : ℤ)) • oneParticleBasis s := by
  change (g : ℂ)^2 • flavorMap ((g : ℂ)⁻¹ • LinearMap.id) (oneParticleBasis s) = _
  rw [rescale_basis, smul_smul, zpow_sub₀ (Circle.coe_ne_zero g)]
  simp [div_eq_mul_inv]

private theorem coefficients_basis (s t : State) :
    coefficients (oneParticleBasis s) t = if s = t then 1 else 0 :=
  oneParticleBasis.equivFun_self _ _

/-- Independent operator identity on all superpositions. -/
theorem rotation_intertwiner (g : Circle) :
    (spinLift g).comp coefficients.toLinearMap = coefficients.toLinearMap.comp (helicityPhase g) := by
  apply oneParticleBasis.ext
  intro s
  funext t
  change ((g : ℂ)^(weight t)) * coefficients (oneParticleBasis s) t =
    coefficients (helicityPhase g (oneParticleBasis s)) t
  rw [helicityPhase_basis, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, coefficients_basis]
  by_cases h : s = t <;> simp [h, weight]

/-- The imported result really composes four actual Clifford operators; it
is not a second definition of a diagonal weight acting on the same basis. -/
theorem four_archived_rotors (g : Circle) (Ψ : Multiplet) :
    rotor g 0 (rotor g 1 (rotor g 2 (rotor g 3 (coefficients Ψ)))) =
      coefficients (helicityPhase (g^2) Ψ) := by
  rw [four_rotors]
  exact LinearMap.congr_fun (rotation_intertwiner (g^2)) Ψ

#print axioms rotation_intertwiner
#print axioms four_archived_rotors
end SharedFock
end AdS5CFT4.SUSY
