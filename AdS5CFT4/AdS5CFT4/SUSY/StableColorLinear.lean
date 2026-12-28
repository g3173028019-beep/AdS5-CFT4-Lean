import AdS5CFT4.SUSY.StableColorGaussRead
import AdS5CFT4.SUSY.StableColorLie
/-! The original tensor Lie action is linear in the color matrix.
Commutation with all physical matrix units suffices. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators

lemma slot_factor {N m:ℕ} (i:Fin m) (A:Matrix (Fin N) (Fin N) ℂ) (x y:ColorWord N m) :
    slotTensor i A x y=A (x i) (y i)*(∏j∈univ.erase i, (1:Matrix (Fin N) (Fin N) ℂ) (x j) (y j)) := by
  change (∏j:Fin m,slotFamily i A j (x j) (y j))=_
  conv_lhs=>rw [←insert_erase (mem_univ i),prod_insert (notMem_erase i _)]
  simp only [slotFamily,if_pos rfl]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [if_neg (ne_of_mem_erase hj)]

lemma slot_add {N m:ℕ} (i:Fin m) (A B:Matrix (Fin N) (Fin N) ℂ) :
    slotTensor i (A+B)=slotTensor i A+slotTensor i B := by
  ext x y
  simp only [slot_factor,Matrix.add_apply,add_mul]

lemma slot_smul {N m:ℕ} (i:Fin m) (z:ℂ) (A:Matrix (Fin N) (Fin N) ℂ) :
    slotTensor i (z • A)=z • slotTensor i A := by
  ext x y
  simp only [slot_factor,Matrix.smul_apply,smul_eq_mul,mul_assoc]

def lieLinear {N m:ℕ} : Matrix (Fin N) (Fin N) ℂ→ₗ[ℂ]ColorTensor N m where
  toFun:=totalSlot
  map_add' A B:=by simp [totalSlot,slot_add,sum_add_distrib]
  map_smul' z A:=by simp [totalSlot,slot_smul,smul_sum]

theorem units_imply_Lie {N m:ℕ} (T:ColorTensor N m)
    (H:∀a b:Fin N,Commute T (totalSlot (unit a b))) : centralizesLie T := by
  intro A
  have S:A=∑a:Fin N,∑b:Fin N,A a b • unit a b := by
    conv_lhs=>rw [matrix_eq_sum_single A]
    simp [unit,smul_single]
  change Commute T (lieLinear A)
  conv=>rhs;rw [S]
  simp only [map_sum,map_smul]
  apply Commute.sum_right
  intro a _
  apply Commute.sum_right
  intro b _
  change T*(A a b • totalSlot (unit a b))=(A a b • totalSlot (unit a b))*T
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun Z:ColorTensor N m=>A a b • Z) ((H a b).eq)

#print axioms units_imply_Lie
end AdS5CFT4.SUSY.StableColor
