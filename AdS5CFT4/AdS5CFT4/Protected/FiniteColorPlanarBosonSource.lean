import AdS5CFT4.Protected.FiniteColorPlanarBosonOrder
import AdS5CFT4.Protected.FiniteColorPlanarPhysicalTV
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Equiv
open scoped Classical BigOperators
variable {K N m:ℕ}
lemma scalar_read00(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r:Fin (m+2))(j:Fin (m+1)):
 permTrace (N:=N) (markLabels (a r,a (secondSlot r j)) a r j) (reorderTrace p (markedOrder r j))=permTrace a p:=by
 rw [scalar_mark_same,actual_scalar_trace_reorder]
lemma scalar_read11(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r:Fin (m+2))(j:Fin (m+1)):
 permTrace (N:=N) (markLabels (a (secondSlot r j),a r) a r j) (reorderTrace p (swappedMarkedOrder r j))=permTrace a p:=by
 rw [scalar_mark_swap,actual_scalar_trace_reorder]
lemma scalar_read01(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r:Fin (m+2))(j:Fin (m+1)):
 permTrace (N:=N) (markLabels (a r,a (secondSlot r j)) a r j) (reorderTrace p (swappedMarkedOrder r j))=permTrace a (graphSwap p r (secondSlot r j)):=by
 rw [scalar_mark_same,swappedMarkedOrder,reorder_swap_read,actual_scalar_trace_reorder]
lemma scalar_read10(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r:Fin (m+2))(j:Fin (m+1)):
 permTrace (N:=N) (markLabels (a (secondSlot r j),a r) a r j) (reorderTrace p (markedOrder r j))=permTrace a (graphSwap p r (secondSlot r j)):=by
 rw [scalar_mark_swap]
 have E:reorderTrace (graphSwap p r (secondSlot r j)) (swappedMarkedOrder r j)=reorderTrace p (markedOrder r j):=by rw [swappedMarkedOrder,reorder_swap_read,graph_swap_invol]
 rw [←E,actual_scalar_trace_reorder]
lemma graph_swap_comm {n:ℕ}(p:Equiv.Perm (Fin n))(r s:Fin n):graphSwap p r s=graphSwap p s r:=by unfold graphSwap;rw [Equiv.swap_comm r s]
def scalarJoinRead(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r s:Fin (m+2)):Mix K 0 N:=
 permTrace a (joinTarget p r s)-permTrace a (graphSwap (joinTarget p r s) r s)
def scalarWeightedJoin(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r s:Fin (m+2)):Mix K 0 N:=
 if r=p s then N • scalarJoinRead a p r s else scalarJoinRead a p r s
theorem actual_scalar_route_diff(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r:Fin (m+2))(j:Fin (m+1)):
 routedTraceOutput (N:=N) (a r,a (secondSlot r j)) a p r j-routedTraceOutput (a (secondSlot r j),a r) a p r j=-(scalarWeightedJoin a p r (secondSlot r j)+scalarWeightedJoin a p (secondSlot r j) r):=by
 unfold routedTraceOutput
 dsimp only
 simp only [scalar_read00,scalar_read01,scalar_read10,scalar_read11]
 unfold scalarWeightedJoin scalarJoinRead
 rw [←graph_swap_comm (joinTarget p (secondSlot r j) r) r (secondSlot r j)]
 by_cases h:r=p (secondSlot r j)
 · by_cases jh:secondSlot r j=p r
   · simp only [if_pos h,if_pos jh,nsmul_sub];abel
   · simp only [if_pos h,if_neg jh,nsmul_sub];abel
 · by_cases jh:secondSlot r j=p r
   · simp only [if_neg h,if_pos jh,nsmul_sub];abel
   · simp only [if_neg h,if_neg jh,nsmul_sub];abel
theorem actual_scalar_routed_pair(hN:0<N)(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2)))(r:Fin (m+2))(j:Fin (m+1)):
 (∑u:LPair K 0,((-1/(2*(N:ℂ)))*scalarPairDensity K u (a r,a (secondSlot r j))*labelPhase a r j) • routedTraceOutput (N:=N) u a p r j)=(N:ℂ)⁻¹ • (scalarWeightedJoin a p r (secondSlot r j)+scalarWeightedJoin a p (secondSlot r j) r):=by
 have NZ:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have E(v:LPair K 0):(∑u:LPair K 0,((-1/(2*(N:ℂ)))*(if u=v then (2:ℂ) else 0)) • routedTraceOutput (N:=N) u a p r j)=(-(N:ℂ)⁻¹) • routedTraceOutput v a p r j:=by
   rw [sum_eq_single v]
   · rw [if_pos rfl,show (-1/(2*(N:ℂ)))*2=-(N:ℂ)⁻¹ by field_simp [NZ] <;> ring]
   · intro u _ hu;simp [hu]
   · simp
 simp_rw [actual_scalar_phase,mul_one,scalarPairDensity,mul_sub,sub_smul]
 rw [sum_sub_distrib,E,E,←smul_sub,actual_scalar_route_diff]
 simp only [smul_neg,neg_smul,neg_neg]
theorem actual_scalar_fixed_source(hN:0<N)(a:Fin (m+2)→Label K 0)(p:Equiv.Perm (Fin (m+2))):
 H (scalarPairDensity K) (permTrace (N:=N) a p)=(N:ℂ)⁻¹ • ∑r:Fin (m+2),∑j:Fin (m+1),(scalarWeightedJoin a p r (secondSlot r j)+scalarWeightedJoin a p (secondSlot r j) r):=by
 rw [actual_H_perm_closed]
 simp_rw [actual_scalar_routed_pair hN,smul_sum]
#print axioms actual_scalar_route_diff
#print axioms actual_scalar_routed_pair
#print axioms actual_scalar_fixed_source
end AdS5CFT4.SUSY.FullMixed
