import AdS5CFT4.SUSY.FullMixedSUSlotAction
import AdS5CFT4.SUSY.FullMixedTraceReadGeneric
import AdS5CFT4.SUSY.FullMixedPermAction
/-! Genuine SU(N) version of the closed graded multitrace
vertex: each letter is individually traceless and the original
H acts, not a newly postulated spin-bit H. Its four graph
outputs, signs, and adjacent N factors are identical because
the projected color corrections were shown to vanish. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

private theorem transportSum {A : Type*} [AddCommMonoid A] {n k : ℕ}
    (e:n=k) (f:Fin k→A) (g:Fin n→A)
    (H:∀ i,f (finCongr e i)=g i) : (∑i,f i)=∑i,g i := by
  rw [← Equiv.sum_comp (finCongr e) f]
  exact sum_congr rfl (fun i _=>H i)

theorem actual_H_su_tuple {K L N m : ℕ} (h : LPair K L→LPair K L→ℂ)
    (f : Fin (m+2)→MMode K L N) :
    H h (suWordState (List.ofFn f)) =
      ∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,
        ((-1/(2*(N:ℂ)))*h u ((f r).1,(f (secondSlot r j)).1)*tuplePhase f r j) •
        suSewCreate u (f r).2 (f (secondSlot r j)).2
          (suWordState (List.ofFn fun i:Fin m=>f (restSlot r j i))) := by
  rw [actual_H_su_slots]
  let e:m+2=(List.ofFn f).length := (List.length_ofFn).symm
  apply transportSum e
  intro r
  let i:=finCongr e r
  have iv:i.val=r.val := rfl
  have E:(List.ofFn f).eraseIdx i.val=List.ofFn (fun t:Fin (m+1)=>f (r.succAbove t)) := by rw [iv,erase_ofFn]
  let d:m+1=((List.ofFn f).eraseIdx i.val).length := by rw [E,List.length_ofFn]
  apply transportSum d
  intro j
  let l:=finCongr d j
  have lv:l.val=j.val := rfl
  have H1:(List.ofFn f).get i=f r := by simp only [List.get_eq_getElem,List.getElem_ofFn]; congr
  have H2:((List.ofFn f).eraseIdx i.val).get l=f (secondSlot r j) := by
    have hget:=congrArg (fun w:Word K L N=>w[l.val]?) E
    have hj:l.val<(List.ofFn (fun t:Fin (m+1)=>f (r.succAbove t))).length := by rw [← E]; exact l.isLt
    rw [List.getElem?_eq_getElem l.isLt,List.getElem?_eq_getElem hj] at hget
    injection hget with hget
    simpa only [List.get_eq_getElem,List.getElem_ofFn,secondSlot,lv] using hget
  apply sum_congr rfl
  intro u _
  change ((-1/(2*(N:ℂ)))*h u (hitPacket (List.ofFn f) i l).1*slotPhase (List.ofFn f) i l) •
    suSewCreate u (hitPacket (List.ofFn f) i l).2.1 (hitPacket (List.ofFn f) i l).2.2
      (suWordState (((List.ofFn f).eraseIdx i.val).eraseIdx l.val)) = _
  simp only [hitPacket,pairPacket,slotPhase,tuplePhase,H1,H2,iv,lv]
  rw [erase_twice_ofFn,erase_ofFn]

theorem su_marked_read {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (c : Fin (m+2)→Fin N) (r : Fin (m+2)) (j : Fin (m+1)) :
    suSewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j))
      (suWordState (restWord a r j (edgeTable π c))) =
      suWordState (swappedMarkedWord u a r j (crossEdges π c r (secondSlot r j)))+
      suWordState (markedWord u a r j (crossEdges π c r (secondSlot r j)))-
      (if c r=c (π (secondSlot r j)) then ∑ z:Fin N,
        suWordState (markedWord u a r j (joinEdges π c r (secondSlot r j) z)) else 0)-
      (if c (secondSlot r j)=c (π r) then ∑ z:Fin N,
        suWordState (markedWord u a r j (joinEdges π c (secondSlot r j) r z)) else 0) := by
  change suSewCreate u (c r,c (π r)) (c (secondSlot r j),c (π (secondSlot r j)))
    (suWordState (restWord a r j (edgeTable π c)))=_
  rw [su_sew_read]
  simp only [crossEdges,joinEdges,swappedWord_update,markedWord_update,markedWord_update_flip]
  by_cases H:c r=c (π (secondSlot r j)) <;> by_cases J:c (secondSlot r j)=c (π r) <;>
    simp only [H,J,if_true,if_false,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.zero_apply,Module.End.mul_apply,suWordState,edgeTable]

theorem suMarkedSum {K L N m : ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) :
    (∑ c:Fin (m+2)→Fin N,suSewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j))
       (suWordState (restWord a r j (edgeTable π c))))=
      traceRoutes (suWordState (K:=K) (L:=L) (N:=N)) u a π r j := by
  simp_rw [su_marked_read]
  exact actual_trace_routes suWordState u a π r j

abbrev suPermTrace {K L N m : ℕ} (a:Fin (m+2)→Label K L) (π:Equiv.Perm (Fin (m+2))) : Mix K L N :=
  traceRead suWordState a π

theorem actual_H_su_perm_closed {K L N m : ℕ} (h:LPair K L→LPair K L→ℂ)
    (a:Fin (m+2)→Label K L) (π:Equiv.Perm (Fin (m+2))) :
    H h (suPermTrace (N:=N) a π)=
    ∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,
      ((-1/(2*(N:ℂ)))*h u (a r,a (secondSlot r j))*labelPhase a r j) •
      traceRoutes (suWordState (K:=K) (L:=L) (N:=N)) u a π r j := by
  have Hread : ∀c:Fin (m+2)→Fin N,
    H h (suWordState (List.ofFn (colorWord a π c)))=
      ∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,
        ((-1/(2*(N:ℂ)))*h u (a r,a (secondSlot r j))*labelPhase a r j) •
        suSewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j))
          (suWordState (restWord a r j (edgeTable π c))) := by
    intro c
    rw [actual_H_su_tuple]
    simp only [tuplePhase_color]
    rfl
  change H h (∑c:Fin (m+2)→Fin N,suWordState (List.ofFn (colorWord a π c)))=_
  rw [map_sum]
  simp only [Hread]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [←smul_sum,suMarkedSum]

#print axioms actual_H_su_tuple
#print axioms suMarkedSum
#print axioms actual_H_su_perm_closed
end AdS5CFT4.SUSY.FullMixed
