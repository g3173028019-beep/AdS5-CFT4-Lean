import AdS5CFT4.Perturbative.SL2CyclicOccupationLabels
import AdS5CFT4.Perturbative.SL2GeneralBetheCount
import AdS5CFT4.Perturbative.SL2CyclicPrimaryBasis
import Mathlib.Data.Finsupp.Multiset
/-! Exact equality between the number of actual strictly ordered real
cyclic one-loop SL2 Bethe branches and the independently measured
kinematic basis multiplicity of the cyclic local-primary coordinate
space. This does not assert completeness or linear independence of
the interacting arbitrary-L Bethe vectors themselves. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Cyclic
open Finset Multiset Finsupp
open AdS5CFT4.Perturbative.SL2.General
set_option backward.isDefEq.respectTransparency false

theorem count_weight_sum {α M:Type*}[Fintype α][DecidableEq α][AddCommMonoid M]
    (s:Multiset α)(f:α→M):(∑i:α,s.count i•f i)=(s.map f).sum:=by
  classical
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s ih=>
    rw [Multiset.map_cons,Multiset.sum_cons]
    simp_rw [Multiset.count_cons,add_nsmul]
    rw [sum_add_distrib,ih]
    have E:(∑i:α,(if i=a then 1 else 0)•f i)=f a:=by
      simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,if_true]
    rw [E,add_comm]

abbrev Occupation(n L:ℕ):Type:={q:Fin (L-1)→ℕ//∑k,q k=n}
def gridOccupancy(n L:ℕ):Grid n L≃Occupation n L:=
  (gridSymEquiv n L).trans (Sym.equivNatSumOfFintype (Fin (L-1)) n)

variable {L:ℕ}[NeZero L]
theorem grid_charge_occupation {n:ℕ}(g:Grid n L):
    (∑k:Fin (L-1),(gridOccupancy n L g).val k•modeLabel k)=
      (gridCharge g.val:ZMod L):=by
  change (∑k:Fin (L-1),((List.ofFn g.val:List (Fin (L-1))):Multiset (Fin (L-1))).count k•modeLabel k)=_
  rw [count_weight_sum]
  change (((List.ofFn g.val).map modeLabel).sum:ZMod L)=_
  rw [List.map_ofFn,List.sum_ofFn]
  unfold gridCharge modeLabel
  push_cast
  rfl

abbrev CyclicGrid(n L:ℕ):Type:={g:Grid n L//L∣gridCharge g.val}
abbrev CyclicOcc(n L:ℕ):Type:={q:Occupation n L//∑k,q.val k•modeLabel k=0}

def cyclicGridOcc(n L:ℕ)[NeZero L]:CyclicGrid n L≃CyclicOcc n L:=
  (gridOccupancy n L).subtypeEquiv (by
    intro g
    rw [grid_charge_occupation,ZMod.natCast_eq_zero_iff])

def cyclicOccGood(n:ℕ):CyclicOcc n L≃GoodMode L n where
  toFun q:=⟨occupancy q.val.val,by rw [occ_degree,q.val.property],occ_zero _,
    by rw [occ_weight];exact q.property⟩
  invFun e:=by
    let q:Fin (L-1)→ℕ:=(occEquiv (L:=L)).symm ⟨e.val,e.property.2.1⟩
    have E:occupancy q=e.val:=congrArg Subtype.val ((occEquiv (L:=L)).apply_symm_apply ⟨e.val,e.property.2.1⟩)
    have N:∑k,q k=n:=by rw [←occ_degree,E];exact e.property.1
    have M:∑k,q k•modeLabel k=0:=by rw [←occ_weight,E];exact e.property.2.2
    exact ⟨⟨q,N⟩,M⟩
  left_inv q:=by
    apply Subtype.ext
    apply Subtype.ext
    exact (occEquiv (L:=L)).left_inv q.val.val
  right_inv e:=by
    apply Subtype.ext
    change occupancy ((occEquiv (L:=L)).symm ⟨e.val,e.property.2.1⟩)=e.val
    exact congrArg (fun f:{e:ZMod L→₀ℕ//e 0=0}=>f.val)
      ((occEquiv (L:=L)).apply_symm_apply ⟨e.val,e.property.2.1⟩)

def cyclicGridGood(n L:ℕ)[NeZero L]:CyclicGrid n L≃GoodMode L n:=
  (cyclicGridOcc n L).trans (cyclicOccGood n)

abbrev CyclicRoots(n L:ℕ):Type:={r:SortedReal n L//totalMomentum r.val=1}
def cyclicGridRootEquiv {n:ℕ}(H:2≤L):CyclicGrid n L≃CyclicRoots n L:=
  (gridRootEquiv H).subtypeEquiv (by intro g;exact (gridRoot_cyclic H g).symm)

theorem actual_cyclic_count {n:ℕ}(H:2≤L):
    Nat.card (GoodMode L n)=Nat.card (CyclicRoots n L):=
  Nat.card_congr ((cyclicGridGood n L).symm.trans (cyclicGridRootEquiv H))
theorem actual_primary_finrank {n:ℕ}(H:2≤L):
    Module.finrank ℂ (PhysicalPrimary L n)=Nat.card (CyclicRoots n L):=by
  classical
  letI:Fintype (CyclicGrid n L):=Fintype.ofFinite _
  letI:Fintype (GoodMode L n):=Fintype.ofEquiv (CyclicGrid n L) (cyclicGridGood n L)
  rw [←physical_span L n,finrank_span_eq_card (modeVector_independent L n),
    ←Nat.card_eq_fintype_card,actual_cyclic_count H]
end AdS5CFT4.Perturbative.SL2.Cyclic
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.actual_cyclic_count

#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.actual_primary_finrank
