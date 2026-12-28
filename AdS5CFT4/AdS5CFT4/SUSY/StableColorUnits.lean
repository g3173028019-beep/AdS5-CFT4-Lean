import AdS5CFT4.SUSY.StableColorSlotAction
import Mathlib.Data.Matrix.Basis
/-! Actual matrix units of the color action on the tensor coordinates.
Their literal row/column support gives the finite Gauss equivariance. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators

def unit {N:ℕ} (a b:Fin N) : Matrix (Fin N) (Fin N) ℂ := Matrix.single a b 1

lemma unit_slot_col {N m:ℕ} (a b:Fin N) (i:Fin m) (x y:ColorWord N m) :
    slotTensor i (unit a b) x y =
      if b=y i ∧ x=Function.update y i a then 1 else 0 := by
  change (∏j:Fin m,slotFamily i (unit a b) j (x j) (y j))=_
  by_cases Y:b=y i
  · by_cases X:x=Function.update y i a
    · rw [if_pos ⟨Y,X⟩]
      apply prod_eq_one
      intro j _
      by_cases J:j=i
      · subst j
        simp [slotFamily,unit,Matrix.single_apply,Y,X]
      · simp [slotFamily,J,Matrix.one_apply,X,Function.update_of_ne J]
    · rw [if_neg (fun H=>X H.2)]
      have E:∃j,x j≠Function.update y i a j := by
        by_contra! H;exact X (funext H)
      obtain ⟨j,H⟩:=E
      apply prod_eq_zero (mem_univ j)
      by_cases J:j=i
      · subst j
        simp [Function.update_self] at H
        simp [slotFamily,unit,Matrix.single_apply,Y,Ne.symm H]
      · rw [Function.update_of_ne J] at H
        simp [slotFamily,J,Matrix.one_apply,H]
  · rw [if_neg (fun H=>Y H.1)]
    apply prod_eq_zero (mem_univ i)
    simp [slotFamily,unit,Matrix.single_apply,Y]

lemma unit_slot_row {N m:ℕ} (a b:Fin N) (i:Fin m) (x y:ColorWord N m) :
    slotTensor i (unit a b) x y =
      if a=x i ∧ y=Function.update x i b then 1 else 0 := by
  rw [unit_slot_col]
  congr 1
  apply propext
  constructor
  · rintro ⟨B,X⟩
    constructor
    · simp [X]
    · funext j
      by_cases J:j=i
      · subst j;simp [B]
      · simp [X,Function.update_of_ne J]
  · rintro ⟨A,Y⟩
    constructor
    · simp [Y]
    · funext j
      by_cases J:j=i
      · subst j;simp [A]
      · simp [Y,Function.update_of_ne J]

lemma unit_mul_tensor_single {N m:ℕ} (a b:Fin N) (i:Fin m) (x y:ColorWord N m) :
    slotTensor i (unit a b)*Matrix.single x y (1:ℂ)=
      if b=x i then Matrix.single (Function.update x i a) y 1 else 0 := by
  ext u v
  by_cases V:v=y
  · subst v
    rw [Matrix.mul_single_apply_same,mul_one]
    by_cases B:b=x i <;> simp [unit_slot_col,B,Matrix.single_apply,eq_comm]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ V]
    by_cases B:b=x i <;> simp [B,Matrix.single_apply,Ne.symm V]

lemma tensor_single_mul_unit {N m:ℕ} (a b:Fin N) (i:Fin m) (x y:ColorWord N m) :
    Matrix.single x y (1:ℂ)*slotTensor i (unit a b)=
      if a=y i then Matrix.single x (Function.update y i b) 1 else 0 := by
  ext u v
  by_cases U:u=x
  · subst u
    rw [Matrix.single_mul_apply_same,one_mul]
    by_cases A:a=y i <;> simp [unit_slot_row,A,Matrix.single_apply,eq_comm]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ U]
    by_cases A:a=y i <;> simp [A,Matrix.single_apply,Ne.symm U]

#print axioms unit_slot_col
#print axioms unit_slot_row
#print axioms unit_mul_tensor_single
#print axioms tensor_single_mul_unit
end AdS5CFT4.SUSY.StableColor
