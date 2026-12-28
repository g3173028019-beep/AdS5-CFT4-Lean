import AdS5CFT4.SUSY.FullMixedMarkedSlots
import AdS5CFT4.SUSY.FullMixedColorRoutingCount
import AdS5CFT4.SUSY.FullMixedSlotHamiltonian
/-! Two marked slots and the remaining ordered word. Each of
the four real color routings now reconnects actual graded
creator words, with no rearrangement of their order. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix)
open scoped Classical BigOperators

def restWord {K L N m : ℕ} (a : Fin (m+2)→Label K L) (r : Fin (m+2)) (j : Fin (m+1))
    (T : ColorTable (m+2) N) : Word K L N :=
  List.ofFn (fun i:Fin m=>(a (restSlot r j i),T (restSlot r j i)))

def markedState {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (r : Fin (m+2)) (j : Fin (m+1)) (T : ColorTable (m+2) N) : Mix K L N :=
  wordState ((u.1,T r)::(u.2,T (secondSlot r j))::restWord a r j T)

def swappedMarkedState {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (r : Fin (m+2)) (j : Fin (m+1)) (T : ColorTable (m+2) N) : Mix K L N :=
  wordState ((u.1,T (secondSlot r j))::(u.2,T r)::restWord a r j T)

lemma restWord_update {K L N m : ℕ} (a : Fin (m+2)→Label K L) (r : Fin (m+2))
    (j : Fin (m+1)) (T : ColorTable (m+2) N) (p q : Ix N) :
    restWord a r j (Function.update (Function.update T r p) (secondSlot r j) q) =
      restWord a r j T := by
  unfold restWord
  apply congrArg List.ofFn
  funext i
  rw [Function.update_of_ne (rest_ne_second r j i),Function.update_of_ne (rest_ne_first r j i)]

lemma marked_update {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (r : Fin (m+2)) (j : Fin (m+1)) (T : ColorTable (m+2) N) (p q : Ix N) :
    markedState u a r j (Function.update (Function.update T r p) (secondSlot r j) q)=
      wordState ((u.1,p)::(u.2,q)::restWord a r j T) := by
  unfold markedState
  rw [restWord_update,Function.update_of_ne (Ne.symm (second_ne_first r j)),
    Function.update_self,Function.update_self]

lemma swapped_marked_update {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (r : Fin (m+2)) (j : Fin (m+1)) (T : ColorTable (m+2) N) (p q : Ix N) :
    swappedMarkedState u a r j (Function.update (Function.update T r p) (secondSlot r j) q)=
      wordState ((u.1,q)::(u.2,p)::restWord a r j T) := by
  unfold swappedMarkedState
  rw [restWord_update,Function.update_self,Function.update_of_ne (Ne.symm (second_ne_first r j)),
    Function.update_self]

lemma marked_update_flip {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (r : Fin (m+2)) (j : Fin (m+1)) (T : ColorTable (m+2) N) (p q : Ix N) :
    markedState u a r j (Function.update (Function.update T (secondSlot r j) q) r p)=
      wordState ((u.1,p)::(u.2,q)::restWord a r j T) := by
  rw [Function.update_comm (second_ne_first r j),marked_update]

theorem marked_sew_read {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (c : Fin (m+2)→Fin N) (r : Fin (m+2)) (j : Fin (m+1)) :
    sewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j)) 
      (wordState (restWord a r j (edgeTable π c))) =
      swappedMarkedState u a r j (crossEdges π c r (secondSlot r j))+
      markedState u a r j (crossEdges π c r (secondSlot r j))-
      (if c r=c (π (secondSlot r j)) then ∑ z:Fin N,
          markedState u a r j (joinEdges π c r (secondSlot r j) z) else 0)-
      (if c (secondSlot r j)=c (π r) then ∑ z:Fin N,
          markedState u a r j (joinEdges π c (secondSlot r j) r z) else 0) := by
  change sewCreate u (c r,c (π r)) (c (secondSlot r j),c (π (secondSlot r j))) 
    (wordState (restWord a r j (edgeTable π c)))=_
  rw [actual_sew_word]
  simp only [crossEdges,joinEdges,swapped_marked_update,marked_update,marked_update_flip]

/-- The marked output is a sum over actual graph edge tables;
the adjacent-loop factor N is a free old color, not imposed. -/
theorem marked_sew_sum {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (r : Fin (m+2)) (j : Fin (m+1)) :
    (∑ c:Fin (m+2)→Fin N,sewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j))
      (wordState (restWord a r j (edgeTable π c)))) =
      (∑ c,swappedMarkedState u a r j (edgeTable (crossTarget π r (secondSlot r j)) c))+
      (∑ c,markedState u a r j (edgeTable (crossTarget π r (secondSlot r j)) c))-
      (if r=π (secondSlot r j) then N • ∑ c,markedState u a r j (edgeTable (joinTarget π r (secondSlot r j)) c)
       else ∑ c,markedState u a r j (edgeTable (joinTarget π r (secondSlot r j)) c))-
      (if secondSlot r j=π r then N • ∑ c,markedState u a r j (edgeTable (joinTarget π (secondSlot r j) r) c)
       else ∑ c,markedState u a r j (edgeTable (joinTarget π (secondSlot r j) r) c)) := by
  simp only [marked_sew_read,sum_add_distrib,sum_sub_distrib]
  rw [actual_cross_sum π r _ (Ne.symm (second_ne_first r j)),
    actual_cross_sum π r _ (Ne.symm (second_ne_first r j)),
    actual_join_sum π r _ (Ne.symm (second_ne_first r j)),
    actual_join_sum π _ r (second_ne_first r j)]

#print axioms marked_sew_read
#print axioms marked_sew_sum
end AdS5CFT4.SUSY.FullMixed
