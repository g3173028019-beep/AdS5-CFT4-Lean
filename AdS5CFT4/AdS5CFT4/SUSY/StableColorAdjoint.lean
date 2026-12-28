import AdS5CFT4.SUSY.StableColorLinear
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-! True Hilbert-Schmidt transpose-adjoint of the color
infinitesimal adjoint action, prior to Fock synthesis. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators Matrix

lemma slot_unit_adjoint' {N m:ℕ} (i:Fin m) (a b:Fin N) :
    (slotTensor i (unit a b):ColorTensor N m)ᴴ=slotTensor i (unit b a) := by
  ext x y
  rw [Matrix.conjTranspose_apply,unit_slot_row,unit_slot_col]
  by_cases H:a=y i ∧ x=Function.update y i b <;> simp [H]

lemma total_unit_adjoint {N m:ℕ} (a b:Fin N) :
    (totalSlot (m:=m) (unit a b))ᴴ=totalSlot (unit b a) := by
  simp only [totalSlot,Matrix.conjTranspose_sum,slot_unit_adjoint']

def colorComm {N m:ℕ} (a b:Fin N) (T:ColorTensor N m) : ColorTensor N m :=
  totalSlot (unit a b)*T-T*totalSlot (unit a b)

def hs {N m:ℕ} (T U:ColorTensor N m) : ℂ := Matrix.trace (Tᴴ*U)

theorem colorComm_adjoint {N m:ℕ} (a b:Fin N) (T U:ColorTensor N m) :
    hs (colorComm a b T) U=hs T (colorComm b a U) := by
  simp only [hs,colorComm,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,total_unit_adjoint,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,Matrix.trace_mul_comm (totalSlot (unit b a)),Matrix.mul_assoc]

#print axioms slot_unit_adjoint'
#print axioms colorComm_adjoint
end AdS5CFT4.SUSY.StableColor
