import AdS5CFT4.SUSY.OnShell
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Multileg Poincaré-supercharge Ward identities for the MHV Grassmann factor
The leg variables are in a *single* exterior algebra: the cross-leg fermionic signs
are not imposed on an ungraded product of separate state spaces. All momenta are
outgoing in complex kinematics; this avoids assuming positive real energies sum
to zero. We prove the supersymmetry of the explicit degree-eight numerator, not
its S-matrix normalization or an identity for interacting loops.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Ward
open AdS5CFT4.SUSY

abbrev LegVector (n : ℕ) := (Fin n × Fin 4) → ℂ
abbrev SuperPoly (n : ℕ) := ExteriorAlgebra ℂ (LegVector n)
variable {n : ℕ}

def qVector (u : Fin n → Weyl) (α : Fin 2) (a : Fin 4) : LegVector n :=
  fun ib ↦ if ib.2 = a then u ib.1 α else 0

def qDual (v : Fin n → Weyl) (d : Fin 2) (b : Fin 4) : Module.Dual ℂ (LegVector n) :=
  ∑ i, v i d • LinearMap.proj (R := ℂ) (φ := fun _ : Fin n × Fin 4 ↦ ℂ) (i,b)

def totalP (u v : Fin n → Weyl) (α d : Fin 2) : ℂ :=
  ∑ i, momentum (u i) (v i) α d

def totalQ (u : Fin n → Weyl) (α : Fin 2) (a : Fin 4) (Ψ : SuperPoly n) : SuperPoly n :=
  ExteriorAlgebra.ι ℂ (qVector u α a) * Ψ

def totalQbar (v : Fin n → Weyl) (d : Fin 2) (b : Fin 4) : SuperPoly n →ₗ[ℂ] SuperPoly n :=
  CliffordAlgebra.contractLeft (qDual v d b)

theorem qDual_qVector (u v : Fin n → Weyl) (α d : Fin 2) (a b : Fin 4) :
    qDual v d b (qVector u α a) = if a = b then totalP u v α d else 0 := by
  by_cases h : a = b
  · subst b; simp [qDual, qVector, totalP, momentum, mul_comm]
  · simp [qDual, qVector, h, Ne.symm h]

theorem multiLegSupertranslations (u v : Fin n → Weyl) (α d : Fin 2) (a b : Fin 4)
    (Ψ : SuperPoly n) : totalQ u α a (totalQbar v d b Ψ) +
      totalQbar v d b (totalQ u α a Ψ) =
      if a = b then totalP u v α d • Ψ else 0 := by
  unfold totalQ totalQbar
  rw [CliffordAlgebra.contractLeft_ι_mul, qDual_qVector]
  split <;> simp

/-- Flavor-major order (A,α); within each flavor the order is spinor component 0,1. -/
def order : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

def qFactors (u : Fin n → Weyl) (j : Fin 8) : LegVector n :=
  qVector u (order.symm j).2 (order.symm j).1

def delta8 (u : Fin n → Weyl) : SuperPoly n := ExteriorAlgebra.ιMulti ℂ 8 (qFactors u)

theorem chiral_ward (u : Fin n → Weyl) (α : Fin 2) (a : Fin 4) :
    totalQ u α a (delta8 u) = 0 := by
  have h := ExteriorAlgebra.ι_mul_prod_list (R := ℂ) (qFactors u) (order (a, α))
  simpa only [qFactors, delta8, totalQ, ExteriorAlgebra.ιMulti_apply, Equiv.symm_apply_apply] using h

/-- A dual vector annihilating all the factors annihilates their exterior product.
This is contraction's actual signed Leibniz rule, not an assigned Ward identity. -/
private theorem contract_exterior_product {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.Dual ℂ V) {m : ℕ} (v : Fin m → V) (h : ∀ i, f (v i) = 0) :
    CliffordAlgebra.contractLeft f (ExteriorAlgebra.ιMulti ℂ m v) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul,
      h 0, zero_smul, ih (Matrix.vecTail v) (fun j ↦ h j.succ), mul_zero, sub_zero]

theorem antichiral_ward (u v : Fin n → Weyl) (conserved : ∀ α d, totalP u v α d = 0)
    (d : Fin 2) (b : Fin 4) : totalQbar v d b (delta8 u) = 0 := by
  apply contract_exterior_product
  intro j
  simp [qFactors, qDual_qVector, conserved]

/-- Therefore both Ward systems annihilate a bosonic dressing of the MHV numerator.
For example, a rational Parke–Taylor factor may be substituted at its regular
points; the Ward identity alone does not fix that factor. -/
theorem dressed_ward (u v : Fin n → Weyl) (conserved : ∀ α d, totalP u v α d = 0)
    (C : ℂ) (α d : Fin 2) (a b : Fin 4) :
    totalQ u α a (C • delta8 u) = 0 ∧ totalQbar v d b (C • delta8 u) = 0 := by
  constructor
  · change ExteriorAlgebra.ι ℂ (qVector u α a) * (C • delta8 u) = 0
    rw [mul_smul_comm]
    change C • totalQ u α a (delta8 u) = 0
    rw [chiral_ward, smul_zero]
  · rw [map_smul, antichiral_ward _ _ conserved, smul_zero]

#print axioms multiLegSupertranslations
#print axioms dressed_ward
end AdS5CFT4.SUSY.Ward
