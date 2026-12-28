import AdS5CFT4.SUSY.FullMixedMarkedTraceOrder
/-! Tuple form of the actual position cut, with the dependent
Fin ranges transported along the checked lengths, not treating
the two input hits as independent positions in the old list. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def tuplePhase {K L N m : ℕ} (f : Fin (m+2)→MMode K L N)
    (r : Fin (m+2)) (j : Fin (m+1)) : ℂ :=
  prefixSign (f r).1 (List.ofFn f) r.val *
    prefixSign (f (secondSlot r j)).1 (List.ofFn (fun i:Fin (m+1)=>f (r.succAbove i))) j.val

private theorem sum_transport {A : Type*} [AddCommMonoid A] {n k : ℕ}
    (e:n=k) (f:Fin k→A) (g:Fin n→A)
    (H:∀ i,f (finCongr e i)=g i) : (∑i,f i)=∑i,g i := by
  rw [← Equiv.sum_comp (finCongr e) f]
  exact sum_congr rfl (fun i _=>H i)

theorem actual_H_tuple {K L N m : ℕ} (h : LPair K L→LPair K L→ℂ)
    (f : Fin (m+2)→MMode K L N) :
    H h (wordState (List.ofFn f)) =
      ∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,
        ((-1/(2*(N:ℂ)))*h u ((f r).1,(f (secondSlot r j)).1)*tuplePhase f r j) •
        sewCreate u (f r).2 (f (secondSlot r j)).2
          (wordState (List.ofFn fun i:Fin m=>f (restSlot r j i))) := by
  rw [actual_H_slot_sew]
  let e:m+2=(List.ofFn f).length := (List.length_ofFn).symm
  apply sum_transport e
  intro r
  let i := finCongr e r
  have iv : i.val=r.val := rfl
  have E : (List.ofFn f).eraseIdx i.val=List.ofFn (fun t:Fin (m+1)=>f (r.succAbove t)) := by
    rw [iv,erase_ofFn]
  let d:m+1=((List.ofFn f).eraseIdx i.val).length := by rw [E,List.length_ofFn]
  apply sum_transport d
  intro j
  let l := finCongr d j
  have lv:l.val=j.val := rfl
  have H1 : (List.ofFn f).get i=f r := by
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr
  have H2 : ((List.ofFn f).eraseIdx i.val).get l=f (secondSlot r j) := by
    have hget := congrArg (fun w:Word K L N=>w[l.val]?) E
    have hj : l.val < (List.ofFn (fun t:Fin (m+1)=>f (r.succAbove t))).length := by rw [← E]; exact l.isLt
    rw [List.getElem?_eq_getElem l.isLt,List.getElem?_eq_getElem hj] at hget
    injection hget with hget
    simpa only [List.get_eq_getElem,List.getElem_ofFn,secondSlot,lv] using hget
  have H3 : ((List.ofFn f).eraseIdx i.val).eraseIdx l.val=List.ofFn (fun k:Fin m=>f (restSlot r j k)) := by
    rw [lv,iv,erase_twice_ofFn]
  apply sum_congr rfl
  intro u _
  change ((-1/(2*(N:ℂ)))*h u (hitPacket (List.ofFn f) i l).1*slotPhase (List.ofFn f) i l) •
    sewCreate u (hitPacket (List.ofFn f) i l).2.1 (hitPacket (List.ofFn f) i l).2.2
      (wordState (((List.ofFn f).eraseIdx i.val).eraseIdx l.val)) = _
  simp only [hitPacket,pairPacket,slotPhase,tuplePhase,H1,H2,iv,lv]
  rw [erase_twice_ofFn,erase_ofFn]

#print axioms actual_H_tuple
end AdS5CFT4.SUSY.FullMixed
