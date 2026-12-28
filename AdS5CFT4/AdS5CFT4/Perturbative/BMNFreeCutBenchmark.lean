import AdS5CFT4.Perturbative.BMNFreeLeadingGram
import Mathlib.GroupTheory.Perm.Fin

/-! Independent actual finite-color check of the vacuum-block
insertion count at J=3,J₁=2,J₂=1. Distinct X,Y impurities
live on the same daughter. The original length-five
parent and length-four-plus-singleton daughter wirings are
literal permutations. Every one of the 5! possible Wick
bijections is counted by its actual flavor and support
condition; no assumed planar combinatorial matrix. -/
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset
open AdS5CFT4.Protected.ColorLoops

def parent5:Equiv.Perm (Fin 5):=finRotate 5
def daughter41:Equiv.Perm (Fin 5):=
  Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 2 3
def pFlavor5(l:Fin 4)(i:Fin 5):Fin 3:=
  if i=0 then 1 else if i.val=l.val+1 then 2 else 0
def dFlavor41(l:Fin 3)(i:Fin 5):Fin 3:=
  if i=0 then 1 else if i.val=l.val+1 then 2 else 0

def benchmarkCount(l:Fin 4)(k:Fin 3):ℕ:=
  ∑p:Equiv.Perm (Fin 5),if ((∀i:Fin 5,dFlavor41 k (p i)=pFlavor5 l i) ∧
    (loopPerm parent5 daughter41 p).supportFinset.card=2) then 1 else 0

theorem benchmark_eq(l:Fin 4)(k:Fin 3):
    benchmarkCount l k=cutCount (dFlavor41 k) (pFlavor5 l) parent5 daughter41:=by
  unfold benchmarkCount cutCount
  apply sum_congr rfl
  intro p _
  have H:(∀i:Fin 5,dFlavor41 k (p i)=pFlavor5 l i)↔dFlavor41 k∘p=pFlavor5 l:=
    ⟨funext,congrFun⟩
  have C:((∀i:Fin 5,dFlavor41 k (p i)=pFlavor5 l i) ∧
      (loopPerm parent5 daughter41 p).supportFinset.card=2) ↔
      (dFlavor41 k∘p=pFlavor5 l ∧ (loopPerm parent5 daughter41 p).IsSwap):=
    and_congr H Equiv.Perm.card_supportFinset_eq_two
  by_cases E:dFlavor41 k∘p=pFlavor5 l ∧ (loopPerm parent5 daughter41 p).IsSwap
  · rw [if_pos E,if_pos (C.mpr E)]
  · rw [if_neg E,if_neg (fun P=>E (C.mp P))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- One nontrivial placement in each gap, checked from
all actual graph bijections rather than a proposed weight.
For fixed k=1 the two parent separations l=1,2 have
multiplicity 2,2, the endpoint diagonal count included. -/
theorem selected_actual_cut_counts:
    benchmarkCount 1 1=2 ∧ benchmarkCount 2 1=2:=by decide

#print axioms benchmark_eq
#print axioms selected_actual_cut_counts
end AdS5CFT4.Perturbative.BMNFreeSplit
