import AdS5CFT4.SUSY.FullMixedMarkedTraceOrder
/-! The already verified colored graph moves are read through
an arbitrary word evaluation. This separates the combinatorial
dummy-color change of variables from the oscillator representation,
so the same graph routing applies to the actual projected words. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix)
open scoped Classical BigOperators

def traceRead {K L N m : ℕ} {W:Type*} [AddCommMonoid W]
    (F:Word K L N→W) (a:Fin (m+2)→Label K L) (π:Equiv.Perm (Fin (m+2))) : W :=
  ∑ c:Fin (m+2)→Fin N,F (List.ofFn fun i=>(a i,c i,c (π i)))

def markedWord {K L N m : ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (r:Fin (m+2)) (j:Fin (m+1)) (T:ColorTable (m+2) N) : Word K L N :=
  (u.1,T r)::(u.2,T (secondSlot r j))::restWord a r j T

def swappedMarkedWord {K L N m : ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (r:Fin (m+2)) (j:Fin (m+1)) (T:ColorTable (m+2) N) : Word K L N :=
  (u.1,T (secondSlot r j))::(u.2,T r)::restWord a r j T

lemma markedWord_update {K L N m : ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (r:Fin (m+2)) (j:Fin (m+1)) (T:ColorTable (m+2) N) (p q:Ix N) :
    markedWord u a r j (Function.update (Function.update T r p) (secondSlot r j) q)=
      (u.1,p)::(u.2,q)::restWord a r j T := by
  unfold markedWord
  rw [restWord_update,Function.update_of_ne (Ne.symm (second_ne_first r j)),
    Function.update_self,Function.update_self]

lemma swappedWord_update {K L N m : ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (r:Fin (m+2)) (j:Fin (m+1)) (T:ColorTable (m+2) N) (p q:Ix N) :
    swappedMarkedWord u a r j (Function.update (Function.update T r p) (secondSlot r j) q)=
      (u.1,q)::(u.2,p)::restWord a r j T := by
  unfold swappedMarkedWord
  rw [restWord_update,Function.update_self,Function.update_of_ne (Ne.symm (second_ne_first r j)),
    Function.update_self]

lemma markedWord_update_flip {K L N m : ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (r:Fin (m+2)) (j:Fin (m+1)) (T:ColorTable (m+2) N) (p q:Ix N) :
    markedWord u a r j (Function.update (Function.update T (secondSlot r j) q) r p)=
      (u.1,p)::(u.2,q)::restWord a r j T := by
  rw [Function.update_comm (second_ne_first r j),markedWord_update]

theorem marked_trace_read {K L N m : ℕ} {W:Type*} [AddCommMonoid W]
    (F:Word K L N→W) (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) :
    (∑ c:Fin (m+2)→Fin N,F (markedWord u a r j (edgeTable π c)))=
      traceRead F (markLabels u a r j) (reorderTrace π (markedOrder r j)) := by
  have H (c : Fin (m+2)→Fin N) : markedWord u a r j (edgeTable π c)=
      List.ofFn (fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (markedOrder r j))
        (colorReindex (markedOrder r j) c) i)) := by
    simp_rw [reindexed_edge]
    rw [List.ofFn_succ,List.ofFn_succ]
    unfold markedWord restWord markLabels
    simp only [Fin.cons_zero,Fin.cons_succ,markOrder_zero,markOrder_one,markOrder_rest]
  simp_rw [H]
  exact Equiv.sum_comp (colorReindex (N:=N) (markedOrder r j))
    (fun c=>F (List.ofFn fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (markedOrder r j)) c i)))

theorem swapped_trace_read {K L N m : ℕ} {W:Type*} [AddCommMonoid W]
    (F:Word K L N→W) (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) :
    (∑ c:Fin (m+2)→Fin N,F (swappedMarkedWord u a r j (edgeTable π c)))=
      traceRead F (markLabels u a r j) (reorderTrace π (swappedMarkedOrder r j)) := by
  have H (c : Fin (m+2)→Fin N) : swappedMarkedWord u a r j (edgeTable π c)=
      List.ofFn (fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (swappedMarkedOrder r j))
        (colorReindex (swappedMarkedOrder r j) c) i)) := by
    simp_rw [reindexed_edge]
    rw [List.ofFn_succ,List.ofFn_succ]
    unfold swappedMarkedWord restWord markLabels
    simp only [Fin.cons_zero,Fin.cons_succ,swapMark_zero,swapMark_one,swapMark_rest]
  simp_rw [H]
  exact Equiv.sum_comp (colorReindex (N:=N) (swappedMarkedOrder r j))
    (fun c=>F (List.ofFn fun i=>(markLabels u a r j i,edgeTable (reorderTrace π (swappedMarkedOrder r j)) c i)))

def traceRoutes {K L N m : ℕ} {W:Type*} [AddCommGroup W]
    (F:Word K L N→W) (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) : W :=
  let s:=secondSlot r j
  let b:=markLabels u a r j
  let τ:=markedOrder r j
  let τ' := swappedMarkedOrder r j
  let t:=traceRead F b (reorderTrace (joinTarget π r s) τ)
  let t':=traceRead F b (reorderTrace (joinTarget π s r) τ)
  traceRead F b (reorderTrace (crossTarget π r s) τ')+
    traceRead F b (reorderTrace (crossTarget π r s) τ)-
    (if r=π s then N • t else t)-
    (if s=π r then N • t' else t')

theorem actual_trace_routes {K L N m : ℕ} {W:Type*} [AddCommGroup W]
    (F:Word K L N→W) (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) :
    (∑c:Fin (m+2)→Fin N,
      (F (swappedMarkedWord u a r j (crossEdges π c r (secondSlot r j)))+
      F (markedWord u a r j (crossEdges π c r (secondSlot r j)))-
      (if c r=c (π (secondSlot r j)) then ∑ z:Fin N,F (markedWord u a r j (joinEdges π c r (secondSlot r j) z)) else 0)-
      (if c (secondSlot r j)=c (π r) then ∑ z:Fin N,F (markedWord u a r j (joinEdges π c (secondSlot r j) r z)) else 0))) =
      traceRoutes F u a π r j := by
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [actual_cross_sum π r _ (Ne.symm (second_ne_first r j)) (fun T=>F (swappedMarkedWord u a r j T)),
    actual_cross_sum π r _ (Ne.symm (second_ne_first r j)) (fun T=>F (markedWord u a r j T)),
    actual_join_sum π r _ (Ne.symm (second_ne_first r j)) (fun T=>F (markedWord u a r j T)),
    actual_join_sum π _ r (second_ne_first r j) (fun T=>F (markedWord u a r j T))]
  simp only [swapped_trace_read,marked_trace_read,traceRoutes]

#print axioms actual_trace_routes
end AdS5CFT4.SUSY.FullMixed
