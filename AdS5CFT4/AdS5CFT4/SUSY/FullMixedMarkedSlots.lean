import AdS5CFT4.SUSY.FullMixedPositionCut
import Mathlib.Data.Fin.SuccPred
/-! Exact relation between list erasure, surviving ordered slot
indices, and the Fin permutation taking chosen ordered inputs
to the front. This is purely the checked combinatorics needed
by the graded cut and color sewing, not a spin-chain approximation. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

theorem erase_ofFn {A : Type*} {n : ℕ} (f : Fin (n+1)→A) (r : Fin (n+1)) :
    (List.ofFn f).eraseIdx r.val = List.ofFn (fun i:Fin n=>f (r.succAbove i)) := by
  have H : r.val < (List.ofFn f).length := by simpa using r.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt H,List.length_ofFn,List.length_ofFn]
    omega
  · intro j hj hk
    have K:j<n := by simpa using hk
    by_cases J:j<r.val
    · rw [List.getElem_eraseIdx_of_lt hj J,List.getElem_ofFn,List.getElem_ofFn,
        Fin.succAbove_of_castSucc_lt _ _ J]
      rfl
    · rw [List.getElem_eraseIdx_of_ge hj (by omega),List.getElem_ofFn,List.getElem_ofFn,
        Fin.succAbove_of_le_castSucc _ _ (by change r.val≤j; omega)]
      rfl

def secondSlot {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) : Fin (m+2) := r.succAbove j
def restSlot {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (i : Fin m) : Fin (m+2) :=
  r.succAbove (j.succAbove i)

lemma second_ne_first {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
  secondSlot r j≠r := Fin.succAbove_ne _ _
lemma rest_ne_first {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (i : Fin m) :
  restSlot r j i≠r := Fin.succAbove_ne _ _
lemma rest_ne_second {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (i : Fin m) :
  restSlot r j i≠secondSlot r j := by
  intro H
  exact (Fin.succAbove_ne j i) (Fin.succAbove_right_injective H)

def markedIndex {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) : Fin (m+2)→Fin (m+2) :=
  Fin.cons r (Fin.cons (secondSlot r j) (restSlot r j))

private lemma cons_inj_of {A : Type*} {n : ℕ} (a : A) (f : Fin n→A)
    (hf : Function.Injective f) (h : ∀ i, f i≠a) : Function.Injective (Fin.cons a f) := by
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j=>?_) j
    · intro _;rfl
    · intro E
      exact False.elim (h j (by simpa using E.symm))
  · refine Fin.cases ?_ (fun j=>?_) j
    · intro E
      exact False.elim (h i (by simpa using E))
    · intro E
      exact congrArg Fin.succ (hf (by simpa using E))

lemma markedIndex_inj {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
    Function.Injective (markedIndex r j) := by
  have H : Fin.cons (secondSlot r j) (restSlot r j)=
      r.succAbove ∘ Fin.cons j j.succAbove := by
    funext i
    cases i using Fin.cases <;> simp [secondSlot,restSlot]
  rw [markedIndex,H]
  apply cons_inj_of
  · exact Fin.succAbove_right_injective.comp (cons_inj_of j j.succAbove Fin.succAbove_right_injective (Fin.succAbove_ne j))
  · intro i
    exact Fin.succAbove_ne r _

def markedOrder {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) : Equiv.Perm (Fin (m+2)) :=
  Equiv.ofBijective (markedIndex r j) (Finite.injective_iff_bijective.mp (markedIndex_inj r j))

lemma erase_twice_ofFn {A : Type*} {m : ℕ} (f : Fin (m+2)→A) (r : Fin (m+2)) (j : Fin (m+1)) :
    ((List.ofFn f).eraseIdx r.val).eraseIdx j.val=
      List.ofFn (fun i:Fin m=>f (restSlot r j i)) := by
  rw [erase_ofFn,erase_ofFn]
  rfl

#print axioms erase_ofFn
#print axioms markedIndex_inj
#print axioms erase_twice_ofFn
end AdS5CFT4.SUSY.FullMixed
