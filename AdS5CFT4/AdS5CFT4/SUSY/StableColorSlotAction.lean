import AdS5CFT4.SUSY.StableColorTensor
/-! Actual individual-slot matrix actions in the tensor-power
color representation. Distinct slots commute. Powers and the
product over all distinct slots derive the full tensor power,
so infinitesimal color generators can be related to it. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Finset Matrix
open scoped Classical BigOperators

def tensorFamily {N m:ℕ} (A:Fin m→Matrix (Fin N) (Fin N) ℂ) : ColorTensor N m :=
  Matrix.of (fun x y=>∏i:Fin m,A i (x i) (y i))

theorem tensorFamily_mul {N m:ℕ} (A B:Fin m→Matrix (Fin N) (Fin N) ℂ) :
    tensorFamily (fun i=>A i*B i)=tensorFamily A*tensorFamily B := by
  ext x y
  simp only [tensorFamily,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [prod_mul_distrib]

theorem tensorFamily_one {N m:ℕ} :
    tensorFamily (fun _ : Fin m=>(1:Matrix (Fin N) (Fin N) ℂ))=1 := by
  change tensorPower (m:=m) (1:Matrix (Fin N) (Fin N) ℂ)=1
  rw [←Matrix.diagonal_one,tensorPower_diagonal]
  simp

def slotFamily {N m:ℕ} (i:Fin m) (A:Matrix (Fin N) (Fin N) ℂ) :
    Fin m→Matrix (Fin N) (Fin N) ℂ := fun j=>if j=i then A else 1

def slotTensor {N m:ℕ} (i:Fin m) (A:Matrix (Fin N) (Fin N) ℂ) : ColorTensor N m :=
  tensorFamily (slotFamily i A)

theorem slotTensor_mul {N m:ℕ} (i:Fin m) (A B:Matrix (Fin N) (Fin N) ℂ) :
    slotTensor i (A*B)=slotTensor i A*slotTensor i B := by
  unfold slotTensor
  rw [←tensorFamily_mul]
  congr 1
  funext j
  by_cases H:j=i <;> simp [slotFamily,H]

lemma slotTensor_one {N m:ℕ} (i:Fin m) : slotTensor i (1:Matrix (Fin N) (Fin N) ℂ)=1 := by
  rw [slotTensor,show slotFamily i (1:Matrix (Fin N) (Fin N) ℂ)=(fun _=>1) by funext j;simp [slotFamily],tensorFamily_one]

theorem slotTensor_pow {N m:ℕ} (i:Fin m) (A:Matrix (Fin N) (Fin N) ℂ) (k:ℕ) :
    slotTensor i (A^k)=slotTensor i A^k := by
  induction k with
  | zero=>simp [slotTensor_one]
  | succ k IH=>rw [pow_succ,slotTensor_mul,IH,pow_succ]

theorem slot_distinct_commute {N m:ℕ} (i j:Fin m) (H:i≠j) (A B:Matrix (Fin N) (Fin N) ℂ) :
    Commute (slotTensor i A) (slotTensor j B) := by
  change tensorFamily (slotFamily i A)*tensorFamily (slotFamily j B)=
    tensorFamily (slotFamily j B)*tensorFamily (slotFamily i A)
  rw [←tensorFamily_mul,←tensorFamily_mul]
  congr 1
  funext k
  by_cases I:k=i
  · subst k;simp [slotFamily,H]
  · by_cases J:k=j
    · subst k;simp [slotFamily,I]
    · simp [slotFamily,I,J]

def partialTensor {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (s:Finset (Fin m)) : ColorTensor N m :=
  tensorFamily (fun j=>if j∈s then A else 1)

lemma partial_empty {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) :
    partialTensor (m:=m) A ∅=1 := by simp [partialTensor,tensorFamily_one]

lemma partial_univ {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) :
    partialTensor A (univ:Finset (Fin m))=tensorPower A := by simp [partialTensor,tensorFamily,tensorPower]

lemma partial_insert {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (s:Finset (Fin m)) (i:Fin m) (hi:i∉s) :
    partialTensor A (insert i s)=slotTensor i A*partialTensor A s := by
  unfold partialTensor slotTensor
  rw [←tensorFamily_mul]
  congr 1
  funext j
  by_cases H:j=i
  · subst j;simp [slotFamily,hi]
  · simp [slotFamily,H]

def totalSlot {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) : ColorTensor N m :=
  ∑i:Fin m,slotTensor i A

#print axioms tensorFamily_mul
#print axioms slotTensor_pow
#print axioms slot_distinct_commute
#print axioms partial_insert
end AdS5CFT4.SUSY.StableColor
