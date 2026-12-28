import AdS5CFT4.SUSY.Ward
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Read off the two-negative-gluon MHV numerator
The component is an actual exterior-coordinate extraction: set all but two
legs to zero, take the top coefficient of the eight remaining Grassmann
variables. Its fourth power is derived from the four R-flavors and not
inserted into the amplitude definition.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Ward
variable {n : ℕ}

def delta8Grade (u : Fin n → Weyl) : ⋀[ℂ]^8 (LegVector n) :=
  exteriorPower.ιMulti ℂ 8 (qFactors u)

theorem delta8Grade_coe (u : Fin n → Weyl) : (delta8Grade u : SuperPoly n) = delta8 u := rfl

/-- Ordered two-slot extraction. For a physical two-negative-gluon component r,s
are distinct. Allowing r=s is harmless and the determinant correctly vanishes. -/
def pickLeg (r s : Fin n) (i : Fin 2) : Fin n := if i = 0 then r else s

def selectTwo (r s : Fin n) : LegVector n →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun w := fun j ↦ w (pickLeg r s (order.symm j).2, (order.symm j).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gluonComponent (r s : Fin n) : (⋀[ℂ]^8 (LegVector n)) →ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv
    ((Pi.basisFun ℂ (Fin 8)).det.compLinearMap (selectTwo r s))

def bracket (u : Fin n → Weyl) (r s : Fin n) : ℂ :=
  u r 0 * u s 1 - u r 1 * u s 0

def spinBlock (u : Fin n → Weyl) (r s : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i α ↦ u (pickLeg r s i) α

theorem spinBlock_det (u : Fin n → Weyl) (r s : Fin n) :
    (spinBlock u r s).det = bracket u r s := by
  simp [Matrix.det_fin_two, spinBlock, pickLeg, bracket]

private def reorder : Fin 8 ≃ Fin 2 × Fin 4 := order.symm.trans (Equiv.prodComm _ _)

theorem readout_matrix (u : Fin n → Weyl) (r s : Fin n) :
    (Pi.basisFun ℂ (Fin 8)).toMatrix (fun i ↦ (selectTwo r s) (qFactors u i)) =
      (Matrix.blockDiagonal (fun _ : Fin 4 ↦ spinBlock u r s)).submatrix reorder reorder := by
  ext i j
  change (if (order.symm i).1 = (order.symm j).1 then
    u (pickLeg r s (order.symm i).2) (order.symm j).2 else 0) = _
  rfl

theorem gluon_numerator (u : Fin n → Weyl) (r s : Fin n) :
    gluonComponent r s (delta8Grade u) = (bracket u r s)^4 := by
  unfold gluonComponent delta8Grade
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply,
      Module.Basis.det_apply, readout_matrix, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp [spinBlock_det]

/-- In particular the Ward solution is genuinely nonzero if a two-leg angle
minor is nonzero; the Ward identities did not come from the zero state. -/
theorem delta8_nonzero_of_bracket (u : Fin n → Weyl) (r s : Fin n) (h : bracket u r s ≠ 0) :
    delta8 u ≠ 0 := by
  intro hz
  have hgrade : delta8Grade u = 0 := Subtype.ext hz
  have he := gluon_numerator u r s
  rw [hgrade, map_zero] at he
  exact pow_ne_zero _ h he.symm

/-- The colour-ordered tree normalization (the inverse cyclic product) is a
separate scattering input. Here we identify its component, not derive that
normalization or the interacting theory. -/
theorem dressed_gluon_component (C : ℂ) (u : Fin n → Weyl) (r s : Fin n) :
    gluonComponent r s (C • delta8Grade u) = C * (bracket u r s)^4 := by
  rw [map_smul, gluon_numerator, smul_eq_mul]

#print axioms gluon_numerator
#print axioms delta8_nonzero_of_bracket
end AdS5CFT4.SUSY.Ward
