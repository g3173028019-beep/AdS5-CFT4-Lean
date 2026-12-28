import AdS5CFT4.Moduli.D3StringJunctionEnergy

/-! Same Einstein-coordinate metric, same physical endpoints. Transform
the upper half plane and all integer doublets simultaneously. Exact
equality of the original curved-junction energy sets follows without
assuming the transformed legs are straight, or changing from Einstein
to string frame. The local common rotation of the charge phases was
already proved in SUSY.SchurPQChargePhase. -/
noncomputable section
namespace AdS5CFT4.Moduli.Junction
open AdS5CFT4.SUSY.IIBSpin
open Matrix UpperHalfPlane Set
open scoped MatrixGroups UpperHalfPlane BigOperators

def pTransform {I : Type*} (M : SL(2,ℤ)) (p q : I → ℤ) : I → ℤ :=
  fun i ↦ M 0 0*p i + M 0 1*q i

def qTransform {I : Type*} (M : SL(2,ℤ)) (p q : I → ℤ) : I → ℤ :=
  fun i ↦ M 1 0*p i + M 1 1*q i

theorem junction_charge_conservation {I : Type*} [Fintype I] (M : SL(2,ℤ))
    (p q : I → ℤ) (hp : ∑ i,p i = 0) (hq : ∑ i,q i = 0) :
    (∑ i,pTransform M p q i)=0 ∧ (∑ i,qTransform M p q i)=0 := by
  constructor
  · simp [pTransform,Finset.sum_add_distrib,←Finset.mul_sum,hp,hq]
  · simp [qTransform,Finset.sum_add_distrib,←Finset.mul_sum,hp,hq]

theorem transformed_leg_tension {I : Type*} (M : SL(2,ℤ)) (p q : I → ℤ) (τ : ℍ) (i : I) :
    junctionTension (pTransform M p q i) (qTransform M p q i) (M • τ) =
    junctionTension (p i) (q i) τ := by
  unfold junctionTension pTransform qTransform
  rw [einstein_tension_SL2Z]

/-- This is invariance of the *whole* stated classical configuration
energy set, as a consequence of the actual independent D1 Legendre
and static curved-metric definitions. Consequently it preserves any
attained calibrated minimum as well. No claim about a full quantum
junction Hilbert space or Montonen--Olive equivalence is made. -/
theorem junctionEnergies_SL2Z {k : ℕ} (α hInf : ℝ) (P : Fin k → D3Transverse)
    (Q : Fin k → ℝ) (a : Fin 3 → D3Transverse) (M : SL(2,ℤ))
    (p q : Fin 3 → ℤ) (τ : ℍ) :
    junctionEnergies α hInf P Q (pTransform M p q) (qTransform M p q) (M • τ) a =
    junctionEnergies α hInf P Q p q τ a := by
  unfold junctionEnergies
  simp_rw [transformed_leg_tension M p q τ]

end AdS5CFT4.Moduli.Junction
#print axioms AdS5CFT4.Moduli.Junction.junction_charge_conservation
#print axioms AdS5CFT4.Moduli.Junction.junctionEnergies_SL2Z
