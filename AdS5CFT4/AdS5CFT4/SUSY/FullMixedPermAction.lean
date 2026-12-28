import AdS5CFT4.SUSY.FullMixedTupleHamiltonian
import AdS5CFT4.SUSY.FullMixedPermTraceGauss
/-! Exact rank-N graded trace-permutation action of the
normal-ordered marked vertex. This is an equality of original
creation states at every finite rank: linear relations and
vanishing traces are retained automatically. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def labelPrefix {K L : ℕ} (b : Label K L) (a : List (Label K L)) (i : ℕ) : ℂ :=
  ((a.take i).map (koszul b)).prod

lemma prefixSign_labels {K L N : ℕ} (b : Label K L) (w : Word K L N) (i : ℕ) :
    prefixSign b w i=labelPrefix b (w.map Prod.fst) i := by
  simp [prefixSign,labelPrefix,List.map_take,List.map_map,Function.comp_def]

def labelPhase {K L m : ℕ} (a : Fin (m+2)→Label K L) (r : Fin (m+2)) (j : Fin (m+1)) : ℂ :=
  labelPrefix (a r) (List.ofFn a) r.val *
    labelPrefix (a (secondSlot r j)) (List.ofFn fun i:Fin (m+1)=>a (r.succAbove i)) j.val

lemma tuplePhase_color {K L N m : ℕ} (a : Fin (m+2)→Label K L) (π : Equiv.Perm (Fin (m+2)))
    (c : Fin (m+2)→Fin N) (r : Fin (m+2)) (j : Fin (m+1)) :
    tuplePhase (colorWord a π c) r j=labelPhase a r j := by
  simp [tuplePhase,labelPhase,prefixSign_labels,colorWord,List.map_ofFn,Function.comp_def]

def routedTraceOutput {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (r : Fin (m+2)) (j : Fin (m+1)) : Mix K L N :=
  let s:=secondSlot r j
  let b:=markLabels u a r j
  let τ:=markedOrder r j
  let τ' := swappedMarkedOrder r j
  let t := permTrace (N:=N) b (reorderTrace (joinTarget π r s) τ)
  let t' := permTrace (N:=N) b (reorderTrace (joinTarget π s r) τ)
  permTrace b (reorderTrace (crossTarget π r s) τ')+
  permTrace b (reorderTrace (crossTarget π r s) τ)-
  (if r=π s then N • t else t)-
  (if s=π r then N • t' else t')

theorem marked_sew_trace {K L N m : ℕ} (u : LPair K L) (a : Fin (m+2)→Label K L)
    (π : Equiv.Perm (Fin (m+2))) (r : Fin (m+2)) (j : Fin (m+1)) :
    (∑ c : Fin (m+2)→Fin N,sewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j))
      (wordState (restWord a r j (edgeTable π c))))=
      routedTraceOutput (N:=N) u a π r j := by
  rw [marked_sew_sum]
  simp only [actual_marked_trace,actual_swapped_trace,routedTraceOutput]

theorem actual_H_perm_closed {K L N m : ℕ} (h : LPair K L→LPair K L→ℂ)
    (a : Fin (m+2)→Label K L) (π : Equiv.Perm (Fin (m+2))) :
    H h (permTrace (N:=N) a π)=
    ∑ r : Fin (m+2),∑ j : Fin (m+1),∑ u : LPair K L,
      ((-1/(2*(N:ℂ)))*h u (a r,a (secondSlot r j))*labelPhase a r j) •
      routedTraceOutput (N:=N) u a π r j := by
  have Hread : ∀ c:Fin (m+2)→Fin N,
    H h (wordState (List.ofFn (colorWord a π c)))=
    ∑ r : Fin (m+2),∑ j : Fin (m+1),∑ u : LPair K L,
      ((-1/(2*(N:ℂ)))*h u (a r,a (secondSlot r j))*labelPhase a r j) •
      sewCreate u (edgeTable π c r) (edgeTable π c (secondSlot r j))
        (wordState (restWord a r j (edgeTable π c))) := by
    intro c
    rw [actual_H_tuple]
    simp only [tuplePhase_color]
    rfl
  change H h (∑ c : Fin (m+2)→Fin N,wordState (List.ofFn (colorWord a π c)))=_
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
  rw [← smul_sum,marked_sew_trace]

#print axioms marked_sew_trace
#print axioms actual_H_perm_closed
end AdS5CFT4.SUSY.FullMixed
