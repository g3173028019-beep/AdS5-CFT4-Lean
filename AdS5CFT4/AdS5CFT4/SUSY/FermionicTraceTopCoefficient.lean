import AdS5CFT4.SUSY.FermionicTracePolarization
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
/-! A genuine top exterior coefficient reading each ordered
2N-variable contribution, killing repeated labels automatically. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTracePolarization
open scoped Classical
open Finset

def eVec (m : ℕ) (i : Fin m) : Fin m→ℂ := Pi.single i 1
def top (m : ℕ) : E (Fin m) := ExteriorAlgebra.ιMulti ℂ m (eVec m)

def topSlot (m : ℕ) : Set.powersetCard (Fin m) m :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.id (Fin m))
def topBasis (m : ℕ) : Module.Basis (Finset (Fin m)) ℂ (E (Fin m)) :=
  (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
def topCoeff (m : ℕ) : E (Fin m)→ₗ[ℂ] ℂ := (topBasis m).coord (topSlot m)

lemma actual_top_basis (m : ℕ) : topBasis m (topSlot m)=top m := by
  rw [topBasis,ExteriorAlgebra.basis_apply_powersetCard]
  unfold top ExteriorAlgebra.ιMulti_family topSlot
  rw [Equiv.symm_apply_apply]
  apply congrArg (ExteriorAlgebra.ιMulti ℂ m)
  funext i
  exact Pi.basisFun_apply ℂ (Fin m) i

theorem top_read (m : ℕ) : topCoeff m (top m)=1 := by
  rw [←actual_top_basis]
  change (topBasis m).repr (topBasis m (topSlot m)) (topSlot m) = 1
  simp

lemma repeated_wedge (m : ℕ) (f : Fin m→Fin m) (h : ¬Function.Injective f) :
    ExteriorAlgebra.ιMulti ℂ m (eVec m∘f)=0 := by
  apply AlternatingMap.map_eq_zero_of_not_injective
  intro H
  exact h (fun i j E => H (congrArg (eVec m) E))

lemma perm_wedge (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    ExteriorAlgebra.ιMulti ℂ m (eVec m∘σ)=Equiv.Perm.sign σ • top m :=
  (ExteriorAlgebra.ιMulti ℂ m).map_perm (eVec m) σ

theorem read_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    topCoeff m (ExteriorAlgebra.ιMulti ℂ m (eVec m∘σ)) =
      ((Equiv.Perm.sign σ:ℤˣ):ℤ) := by
  rw [perm_wedge,Units.smul_def,map_zsmul,top_read]
  exact zsmul_one _

#print axioms top_read
#print axioms read_perm
end AdS5CFT4.SUSY.FermionicTracePolarization
