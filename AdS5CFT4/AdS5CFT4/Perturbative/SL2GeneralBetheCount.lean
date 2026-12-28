import AdS5CFT4.Perturbative.SL2GeneralBetheConverse
import AdS5CFT4.Perturbative.SL2GeneralBetheCyclicity
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Sort
/-! # Exact finite count of strictly ordered real one-loop SL2 Bethe branches.
The genuine roots and their admissible strictly distinct log branches
are now proved in both directions. Sorting multisets identifies
admissible offsets with a symmetric power, yielding binomial count.
The cyclic subset retains exactly the independent total-momentum
condition proved earlier, not the count of all branches. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open Finset

abbrev Grid(n L:ℕ):Type:={k:Fin n→Fin (L-1)//Monotone k}
abbrev SortedReal(n L:ℕ):Type:={r:Fin n→ℝ//StrictMono r ∧ ∀i,rationalBethe L r i}

def gridToRoots {n L:ℕ}(HL:2≤L)(k:Grid n L):SortedReal n L:=
  ⟨Classical.choose (physical_grid_roots HL k.val k.property),
    (Classical.choose_spec (physical_grid_roots HL k.val k.property)).1.1,
    (Classical.choose_spec (physical_grid_roots HL k.val k.property)).1.2.2⟩

theorem gridToRoots_phase {n L:ℕ}(HL:2≤L)(k:Grid n L):
    ∀i,phase L (gridToRoots HL k).val ((gridToRoots HL k).val i)=target (gridOffset k.val) i:=
  (Classical.choose_spec (physical_grid_roots HL k.val k.property)).1.2.1

theorem gridToRoots_bijective {n L:ℕ}(HL:2≤L):Function.Bijective (gridToRoots (n:=n) HL):=by
  constructor
  · intro a b H
    apply Subtype.ext
    apply grid_target_injective
    intro i
    rw [←gridToRoots_phase HL a i,←gridToRoots_phase HL b i,H]
  · intro r
    obtain ⟨k,K,_⟩:=every_sorted_real_grid HL r.val r.property.1 r.property.2
    let g:Grid n L:=⟨k,K.1⟩
    refine ⟨g,?_⟩
    apply Subtype.ext
    exact actual_stationary_unique HL (target (gridOffset k)) _ _ (gridToRoots_phase HL g) K.2

def gridRootEquiv {n L:ℕ}(HL:2≤L):Grid n L≃SortedReal n L:=
  Equiv.ofBijective (gridToRoots HL) (gridToRoots_bijective HL)

def gridToSym {n L:ℕ}(g:Grid n L):Sym (Fin (L-1)) n:=
  ⟨(List.ofFn g.val:Multiset (Fin (L-1))),by simp⟩

def symList {n L:ℕ}(s:Sym (Fin (L-1)) n):List (Fin (L-1)):=
  (s:Multiset (Fin (L-1))).sort (·≤·)

theorem symList_length {n L:ℕ}(s:Sym (Fin (L-1)) n):(symList s).length=n:=by
  unfold symList
  rw [Multiset.length_sort]
  exact s.property

def symToFun {n L:ℕ}(s:Sym (Fin (L-1)) n)(i:Fin n):Fin (L-1):=
  (symList s).get ⟨i.val,by rw [symList_length];exact i.isLt⟩

theorem symToFun_list {n L:ℕ}(s:Sym (Fin (L-1)) n):List.ofFn (symToFun s)=symList s:=by
  apply List.ext_getElem
  · simp [symList_length]
  · intro i A B
    simp [symToFun,List.getElem_ofFn]

theorem symToFun_monotone {n L:ℕ}(s:Sym (Fin (L-1)) n):Monotone (symToFun s):=by
  apply List.sortedLE_ofFn_iff.mp
  rw [symToFun_list,List.sortedLE_iff_pairwise]
  exact Multiset.pairwise_sort _ _

def gridSymEquiv(n L:ℕ):Grid n L≃Sym (Fin (L-1)) n where
  toFun:=gridToSym
  invFun:=fun s=>⟨symToFun s,symToFun_monotone s⟩
  left_inv:=by
    intro g
    apply Subtype.ext
    funext i
    change symToFun (gridToSym g) i=g.val i
    have H:symList (gridToSym g)=List.ofFn g.val:=by
      unfold symList gridToSym
      change (List.ofFn g.val:Multiset (Fin (L-1))).sort (·≤·)=_
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (g.property.sortedLE_ofFn.pairwise)
    unfold symToFun
    simp [H]
  right_inv:=by
    intro s
    apply Subtype.ext
    change ((List.ofFn (symToFun s):List (Fin (L-1))):Multiset (Fin (L-1)))=s.val
    rw [symToFun_list]
    exact Multiset.sort_eq _ _

theorem sorted_real_count {n L:ℕ}(HL:2≤L):
    Nat.card (SortedReal n L)=(n+L-2).choose n:=by
  classical
  letI:Fintype (Grid n L):=Fintype.ofFinite _
  rw [←Nat.card_congr (gridRootEquiv (n:=n) HL),Nat.card_eq_fintype_card,
      Fintype.card_congr (gridSymEquiv n L),Sym.card_sym_eq_choose,Fintype.card_fin]
  congr 1
  omega

theorem gridRoot_cyclic {n L:ℕ}(HL:2≤L)(k:Grid n L):
    totalMomentum (gridRootEquiv HL k).val=1↔L∣gridCharge k.val:=by
  exact actual_cyclic_iff HL k.val _ (gridToRoots_phase HL k)
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.sorted_real_count
#print axioms AdS5CFT4.Perturbative.SL2.General.gridRoot_cyclic
