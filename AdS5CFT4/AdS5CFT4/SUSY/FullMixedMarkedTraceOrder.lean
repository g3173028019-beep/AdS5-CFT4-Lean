import AdS5CFT4.SUSY.FullMixedMarkedSew
/-! Marked-output color graphs are actual multitrace permutation
states in a new slot order, by a bona fide color relabeling.
No commuting/reversing odd creators is needed: output creation
order is exactly prefix pair followed by undeleted slots. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def markLabels {K L m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (r : Fin (m+2)) (j : Fin (m+1)) : Fin (m+2)→Label K L :=
  Fin.cons u.1 (Fin.cons u.2 (fun i=>a (restSlot r j i)))

def reorderTrace {m : ℕ} (π τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  (τ.trans π).trans τ.symm

def colorReindex {m N : ℕ} (τ : Equiv.Perm (Fin m)) :
    (Fin m→Fin N) ≃ (Fin m→Fin N) where
  toFun c i:=c (τ i)
  invFun c i:=c (τ.symm i)
  left_inv c:=by funext i;simp
  right_inv c:=by funext i;simp

def swappedMarkedOrder {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) : Equiv.Perm (Fin (m+2)) :=
  (markedOrder r j).trans (Equiv.swap r (secondSlot r j))

lemma markOrder_zero {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
    markedOrder r j 0=r := rfl
lemma markOrder_one {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
    markedOrder r j (Fin.succ (0:Fin (m+1)))=secondSlot r j := rfl
lemma markOrder_rest {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (i : Fin m) :
    markedOrder r j i.succ.succ=restSlot r j i := rfl

lemma swapMark_zero {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
    swappedMarkedOrder r j 0=secondSlot r j := by
  simp [swappedMarkedOrder,markOrder_zero]
lemma swapMark_one {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) :
    swappedMarkedOrder r j (Fin.succ (0:Fin (m+1)))=r := by
  change Equiv.swap r (secondSlot r j) (markedOrder r j (Fin.succ (0:Fin (m+1))))=r
  rw [markOrder_one,Equiv.swap_apply_right]
lemma swapMark_rest {m : ℕ} (r : Fin (m+2)) (j : Fin (m+1)) (i : Fin m) :
    swappedMarkedOrder r j i.succ.succ=restSlot r j i := by
  simp [swappedMarkedOrder,markOrder_rest,Equiv.swap_apply_of_ne_of_ne,
    rest_ne_first r j i,rest_ne_second r j i]

lemma reindexed_edge {N m : ℕ} (π τ : Equiv.Perm (Fin m)) (c : Fin m→Fin N) (i : Fin m) :
    edgeTable (reorderTrace π τ) (colorReindex τ c) i=edgeTable π c (τ i) := by
  simp [edgeTable,reorderTrace,colorReindex]

theorem marked_word_read {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (c : Fin (m+2)→Fin N) (r : Fin (m+2)) (j : Fin (m+1)) :
    markedState u a r j (edgeTable π c)=wordState
      (List.ofFn fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (markedOrder r j))
        (colorReindex (markedOrder r j) c) i)) := by
  simp_rw [reindexed_edge]
  rw [List.ofFn_succ,List.ofFn_succ]
  unfold markedState restWord markLabels
  simp only [Fin.cons_zero,Fin.cons_succ,markOrder_zero,markOrder_one,markOrder_rest]

theorem swapped_word_read {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (c : Fin (m+2)→Fin N) (r : Fin (m+2)) (j : Fin (m+1)) :
    swappedMarkedState u a r j (edgeTable π c)=wordState
      (List.ofFn fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (swappedMarkedOrder r j))
        (colorReindex (swappedMarkedOrder r j) c) i)) := by
  simp_rw [reindexed_edge]
  rw [List.ofFn_succ,List.ofFn_succ]
  unfold swappedMarkedState restWord markLabels
  simp only [Fin.cons_zero,Fin.cons_succ,swapMark_zero,swapMark_one,swapMark_rest]

theorem actual_marked_trace {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (r : Fin (m+2)) (j : Fin (m+1)) :
    (∑ c : Fin (m+2)→Fin N,markedState u a r j (edgeTable π c))=
      permTrace (markLabels u a r j) (reorderTrace π (markedOrder r j)) := by
  simp_rw [marked_word_read]
  exact Equiv.sum_comp (colorReindex (N:=N) (markedOrder r j))
    (fun c=>wordState (List.ofFn fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (markedOrder r j)) c i)))

theorem actual_swapped_trace {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (r : Fin (m+2)) (j : Fin (m+1)) :
    (∑ c : Fin (m+2)→Fin N,swappedMarkedState u a r j (edgeTable π c))=
      permTrace (markLabels u a r j) (reorderTrace π (swappedMarkedOrder r j)) := by
  simp_rw [swapped_word_read]
  exact Equiv.sum_comp (colorReindex (N:=N) (swappedMarkedOrder r j))
    (fun c=>wordState (List.ofFn fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (swappedMarkedOrder r j)) c i)))

#print axioms actual_marked_trace
#print axioms actual_swapped_trace
end AdS5CFT4.SUSY.FullMixed
