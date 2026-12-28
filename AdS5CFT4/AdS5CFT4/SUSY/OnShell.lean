import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! # On-shell N=4 supertranslations in four dimensions

One massless colour component, complex spinor-helicity variables. The colour label
is a spectator; this module is not an assertion of symmetry of the interacting action.
The one-particle superfield is the actual exterior algebra on four complex generators,
not a set of named component labels. The supercharge normalization here is
`{q,qbar} = δ P` (multiply both by √2 for the `2P` convention).
-/
noncomputable section
namespace AdS5CFT4.SUSY

abbrev Weyl := Fin 2 → ℂ
abbrev RVector := Fin 4 → ℂ
abbrev Multiplet := ExteriorAlgebra ℂ RVector

def rBasis (a : Fin 4) : RVector := Pi.single a 1
def rCovector (a : Fin 4) : Module.Dual ℂ RVector := LinearMap.proj a

def wedge (v : RVector) (Ψ : Multiplet) : Multiplet := ExteriorAlgebra.ι ℂ v * Ψ
def insert (f : Module.Dual ℂ RVector) : Multiplet →ₗ[ℂ] Multiplet :=
  CliffordAlgebra.contractLeft f

@[simp] theorem wedge_smul (v : RVector) (c : ℂ) (Ψ : Multiplet) :
    wedge v (c • Ψ) = c • wedge v Ψ := mul_smul_comm _ _ _

theorem wedge_wedge (u v : RVector) (Ψ : Multiplet) :
    wedge u (wedge v Ψ) + wedge v (wedge u Ψ) = 0 := by
  unfold wedge
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem insert_insert (f g : Module.Dual ℂ RVector) (Ψ : Multiplet) :
    insert f (insert g Ψ) + insert g (insert f Ψ) = 0 := by
  exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm f g Ψ)

theorem wedge_insert (u : RVector) (f : Module.Dual ℂ RVector) (Ψ : Multiplet) :
    wedge u (insert f Ψ) + insert f (wedge u Ψ) = (f u) • Ψ := by
  unfold wedge insert
  rw [CliffordAlgebra.contractLeft_ι_mul]
  abel

theorem rPairing (b a : Fin 4) : rCovector b (rBasis a) = if a = b then 1 else 0 := by
  classical
  change (Pi.single a 1 : RVector) b = _
  by_cases h : a = b
  · subst b; simp
  · simp [h, Ne.symm h]

/-- Chiral and antichiral spinor indices are represented in chosen Weyl frames.
The dotted variable is independent until a real momentum slice is chosen. -/
def momentum (ls lt : Weyl) (α d : Fin 2) : ℂ := ls α * lt d

def q (ls : Weyl) (α : Fin 2) (a : Fin 4) (Ψ : Multiplet) : Multiplet :=
  ls α • wedge (rBasis a) Ψ

def qbar (lt : Weyl) (d : Fin 2) (b : Fin 4) (Ψ : Multiplet) : Multiplet :=
  lt d • insert (rCovector b) Ψ

theorem q_q (u v : Weyl) (α β : Fin 2) (a b : Fin 4) (Ψ : Multiplet) :
    q u α a (q v β b Ψ) + q v β b (q u α a Ψ) = 0 := by
  simp only [q, wedge_smul, smul_smul]
  rw [mul_comm (v β) (u α), ← smul_add, wedge_wedge, smul_zero]

theorem qbar_qbar (u v : Weyl) (d e : Fin 2) (a b : Fin 4) (Ψ : Multiplet) :
    qbar u d a (qbar v e b Ψ) + qbar v e b (qbar u d a Ψ) = 0 := by
  simp only [qbar, map_smul, smul_smul]
  rw [mul_comm (v e) (u d), ← smul_add, insert_insert, smul_zero]

/-- The mixed bracket on all sixteen components, not only on the bosonic vacuum. -/
theorem q_qbar (u v : Weyl) (α d : Fin 2) (a b : Fin 4) (Ψ : Multiplet) :
    q u α a (qbar v d b Ψ) + qbar v d b (q u α a Ψ) =
      if a = b then momentum u v α d • Ψ else 0 := by
  classical
  simp only [q, qbar, wedge_smul, map_smul, smul_smul]
  rw [mul_comm (v d) (u α), ← smul_add, wedge_insert, rPairing]
  by_cases h : a = b <;> simp [h, momentum]

/-- The translation in the bracket is on the massless shell: the spinor determinant
(vanishing iff null after imposing the real Lorentz slice) is zero. -/
theorem momentum_det_zero (u v : Weyl) :
    momentum u v 0 0 * momentum u v 1 1 - momentum u v 0 1 * momentum u v 1 0 = 0 := by
  unfold momentum; ring

/-- Acting on the positive-helicity vacuum and contracting back has unit residue
in equal flavor, and vanishes in distinct flavor. -/
theorem contract_one_particle (a b : Fin 4) :
    insert (rCovector b) (wedge (rBasis a) 1) =
      if a = b then (1 : Multiplet) else 0 := by
  classical
  simp only [wedge, mul_one, insert, CliffordAlgebra.contractLeft_ι]
  rw [rPairing]
  by_cases h : a = b <;> simp [h]

#print axioms q_qbar
#print axioms q_q
#print axioms qbar_qbar
#print axioms momentum_det_zero
end AdS5CFT4.SUSY
