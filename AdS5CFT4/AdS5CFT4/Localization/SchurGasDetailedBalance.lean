import AdS5CFT4.Localization.SchurGasOccupation
/-! # Canonical Schur gas exact occupation detailed balance
Purely finite-rank, all Fourier modes. Swapping two specific
integer modes is an actual bijection of the original assignment
space; on the one-occupied/one-empty event the single changed
weight ratio is exact. Thus the two edge-event probabilities
obey detailed balance, without a grand-canonical replacement.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def occupied{n:ℕ}(a:Fin n→ℤ)(p:ℤ):Prop:=∃i,a i=p
instance occupiedDecidable{n:ℕ}(a:Fin n→ℤ)(p:ℤ):Decidable (occupied a p):=by unfold occupied;infer_instance
def occEvent{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p:ℤ):ℝ:=if occupied a p then occupation r a else 0
def edgeEvent{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p k:ℤ):ℝ:=
  if occupied a p ∧ ¬occupied a k then occupation r a else 0
def rawPartition(n:ℕ)(r:ℝ):ℝ:=∑'a:Fin n→ℤ,occupation r a
def occProb(n:ℕ)(r:ℝ)(p:ℤ):ℝ:=(∑'a:Fin n→ℤ,occEvent r a p)/rawPartition n r
def edgeProb(n:ℕ)(r:ℝ)(p k:ℤ):ℝ:=(∑'a:Fin n→ℤ,edgeEvent r a p k)/rawPartition n r
theorem raw_pos(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):0<rawPartition n r:=by
  let a:Fin n→ℤ:=fun i↦(i.val:ℤ)
  have A:Function.Injective a:=by
    intro i j H;apply Fin.ext
    change (i.val:ℤ)=(j.val:ℤ) at H
    exact_mod_cast H
  have B:0<occupation r a:=by
    unfold occupation;rw [if_pos A];exact prod_pos (fun i _↦positive R _)
  exact (occupation_summable n R R1).tsum_pos (fun b↦occupation_nonneg R b) a B
theorem occEvent_bound{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ)(p:ℤ):
    0 ≤ occEvent r a p ∧ occEvent r a p≤ occupation r a:=by
  unfold occEvent;split_ifs <;>simp [occupation_nonneg R]
theorem edgeEvent_bound{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ)(p k:ℤ):
    0 ≤ edgeEvent r a p k ∧ edgeEvent r a p k≤ occupation r a:=by
  unfold edgeEvent;split_ifs <;>simp [occupation_nonneg R]
theorem occEvent_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):
    Summable (fun a:Fin n→ℤ↦occEvent r a p):=
  Summable.of_nonneg_of_le (fun a↦(occEvent_bound R a p).1) (fun a↦(occEvent_bound R a p).2) (occupation_summable n R R1)
theorem edgeEvent_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):
    Summable (fun a:Fin n→ℤ↦edgeEvent r a p k):=
  Summable.of_nonneg_of_le (fun a↦(edgeEvent_bound R a p k).1) (fun a↦(edgeEvent_bound R a p k).2) (occupation_summable n R R1)

def swapAssign(n:ℕ)(p k:ℤ):(Fin n→ℤ)≃(Fin n→ℤ):=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.swap p k)
theorem swap_apply{n:ℕ}(p k:ℤ)(a:Fin n→ℤ)(i:Fin n):
    swapAssign n p k a i=Equiv.swap p k (a i):=rfl
theorem swap_inj_iff{n:ℕ}(p k:ℤ)(a:Fin n→ℤ):
    Function.Injective (swapAssign n p k a)↔Function.Injective a:=by
  constructor
  · intro H i j E;apply H;simp [swap_apply,E]
  · intro H;exact (Equiv.swap p k).injective.comp H
theorem swap_occ{n:ℕ}(a:Fin n→ℤ)(p k j:ℤ):
    occupied (swapAssign n p k a) j ↔ occupied a (Equiv.swap p k j):=by
  unfold occupied
  constructor
  · rintro ⟨i,E⟩
    rw [swap_apply] at E
    refine ⟨i,?_⟩
    simpa using congrArg (Equiv.swap p k) E
  · rintro ⟨i,E⟩
    exact ⟨i,by rw [swap_apply,E];simp⟩

theorem swap_weight{n:ℕ}(r:ℝ)(a:Fin n→ℤ){p k:ℤ}(A:Function.Injective a)
    (H:occupied a p)(K:¬occupied a k):
    lambda r p*productWeight r (swapAssign n p k a)=lambda r k*productWeight r a:=by
  obtain ⟨i,I⟩:=H
  have E:∏j∈univ.erase i,lambda r (swapAssign n p k a j)=∏j∈univ.erase i,lambda r (a j):=by
    apply prod_congr rfl;intro j J
    have P:a j≠p:=fun h↦(ne_of_mem_erase J) (A (h.trans I.symm))
    have Q:a j≠k:=fun h↦K ⟨j,h⟩
    rw [swap_apply,Equiv.swap_apply_of_ne_of_ne P Q]
  unfold productWeight
  rw [←mul_prod_erase univ (fun j↦lambda r (swapAssign n p k a j)) (mem_univ i),
    ←mul_prod_erase univ (fun j↦lambda r (a j)) (mem_univ i),E,swap_apply,I,Equiv.swap_apply_left]
  ring
theorem swap_event{n:ℕ}(r:ℝ)(a:Fin n→ℤ)(p k:ℤ):
    lambda r p*edgeEvent r (swapAssign n p k a) k p=lambda r k*edgeEvent r a p k:=by
  classical
  have E:((occupied (swapAssign n p k a) k)∧¬occupied (swapAssign n p k a) p)↔
      (occupied a p ∧ ¬occupied a k):=by simp only [swap_occ,Equiv.swap_apply_right,Equiv.swap_apply_left]
  by_cases H:occupied a p ∧ ¬occupied a k
  · unfold edgeEvent
    rw [if_pos H,if_pos (E.mpr H)]
    by_cases A:Function.Injective a
    · unfold occupation
      rw [if_pos A,if_pos ((swap_inj_iff p k a).mpr A)]
      exact swap_weight r a A H.1 H.2
    · have B:¬Function.Injective (swapAssign n p k a):=fun J↦A ((swap_inj_iff p k a).mp J)
      simp [occupation,A,B]
  · have J:¬(occupied (swapAssign n p k a) k ∧ ¬occupied (swapAssign n p k a) p):=fun K↦H (E.mp K)
    simp [edgeEvent,H,J]
theorem detailed_balance(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):
    lambda r p*edgeProb n r k p=lambda r k*edgeProb n r p k:=by
  have E:
    lambda r p*(∑'a:Fin n→ℤ,edgeEvent r a k p)=lambda r k*(∑'a:Fin n→ℤ,edgeEvent r a p k):=by
    rw [←(swapAssign n p k).tsum_eq (fun a↦edgeEvent r a k p),←tsum_mul_left,←tsum_mul_left]
    simp_rw [swap_event]
  unfold edgeProb
  calc _=(lambda r p*(∑'a:Fin n→ℤ,edgeEvent r a k p))/rawPartition n r:=by ring
       _=_:=by rw [E];ring

theorem occupancy_difference(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(p k:ℤ):
    occProb n r p-occProb n r k=edgeProb n r p k-edgeProb n r k p:=by
  have E:∀a:Fin n→ℤ,occEvent r a p-occEvent r a k=edgeEvent r a p k-edgeEvent r a k p:=by
    intro a
    by_cases P:occupied a p <;>by_cases K:occupied a k <;>simp [occEvent,edgeEvent,P,K]
  unfold occProb edgeProb
  rw [←sub_div,←sub_div,←Summable.tsum_sub (occEvent_sum n R R1 p) (occEvent_sum n R R1 k),
    ←Summable.tsum_sub (edgeEvent_sum n R R1 p k) (edgeEvent_sum n R R1 k p)]
  simp_rw [E]
#print axioms detailed_balance
#print axioms occupancy_difference
end AdS5CFT4.Localization.SchurGas
