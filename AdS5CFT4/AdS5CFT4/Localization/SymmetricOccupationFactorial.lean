import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Exact marked-occupation statistics of arbitrary finite symmetric
representations. Splitting each color into r_i+1 distinguishable bins
and reserving r_i markings gives a genuine finite type bijection,
rather than inferring higher moments from a few ranks. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.SymmetricOccupationFactorial
universe u
variable {α:Type u}[Fintype α][DecidableEq α]
abbrev Comp (α:Type*)[Fintype α](k:ℕ):={p:α→ℕ // ∑i,p i=k}
instance compFinite (α:Type*)[Fintype α][DecidableEq α](k:ℕ):Fintype (Comp α k):=
  Fintype.ofEquiv (Sym α k) (Sym.equivNatSumOfFintype α k)

def markedTotal(r:α→ℕ):ℕ:=∑i,r i
abbrev Bins(r:α→ℕ):=Σi:α,Fin (r i+1)
abbrev Eligible(r:α→ℕ)(m:ℕ):= {p:Comp α (m+markedTotal r) // ∀i,r i≤p.val i}
def flatten(r:α→ℕ)(m:ℕ)(p:Comp (Bins r) m):Eligible r m:=
  ⟨⟨fun i↦r i+∑j:Fin (r i+1),p.val ⟨i,j⟩,by
      rw [sum_add_distrib,←Fintype.sum_sigma,p.prop,markedTotal,add_comm]⟩,
    fun i↦Nat.le_add_right _ _⟩
def split (r:α→ℕ)(m:ℕ)(p:Comp (Bins r) m):
    (i:α)→Comp (Fin (r i+1)) ((flatten r m p).val.val i-r i):=
  fun i↦⟨fun j↦p.val ⟨i,j⟩,by simp [flatten]⟩

def assemble (r:α→ℕ)(m:ℕ)(v:Σp:Eligible r m,(i:α)→Comp (Fin (r i+1)) (p.val.val i-r i)):
    Comp (Bins r) m:=
  ⟨fun z↦(v.2 z.1).val z.2,by
    rw [Fintype.sum_sigma]
    simp_rw [fun i↦(v.2 i).prop]
    have H:(∑i,(v.1.val.val i-r i))+(∑i,r i)=∑i,v.1.val.val i:=by
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun i _↦Nat.sub_add_cancel (v.1.prop i))
    rw [v.1.val.prop] at H
    exact Nat.add_right_cancel (show (∑i,(v.1.val.val i-r i))+(∑i,r i)=m+(∑i,r i) by simpa only [markedTotal] using H)⟩

theorem fiber_heq (r:α→ℕ)(m:ℕ){p q:Eligible r m}(E:p=q)
    (f:(i:α)→Comp (Fin (r i+1)) (p.val.val i-r i))
    (g:(i:α)→Comp (Fin (r i+1)) (q.val.val i-r i))
    (H:∀i j,(f i).val j=(g i).val j):HEq f g:=by
  subst q
  apply heq_of_eq
  funext i
  apply Subtype.ext
  funext j
  exact H i j
def markingEquiv(r:α→ℕ)(m:ℕ):
    Comp (Bins r) m ≃ Σp:Eligible r m,(i:α)→Comp (Fin (r i+1)) (p.val.val i-r i) where
  toFun p:=⟨flatten r m p,split r m p⟩
  invFun:=assemble r m
  left_inv p:=Subtype.ext (by funext z;rfl)
  right_inv v:=by
    have E:flatten r m (assemble r m v)=v.1:=by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change r i+∑j:Fin (r i+1),(v.2 i).val j=v.1.val.val i
      rw [(v.2 i).prop,Nat.add_comm,Nat.sub_add_cancel (v.1.prop i)]
    apply Sigma.ext E
    exact fiber_heq r m E _ _ (fun _ _↦rfl)

theorem comp_count(β:Type*)[Fintype β][DecidableEq β](m:ℕ):
    Fintype.card (Comp β m)=((Fintype.card β)+m-1).choose m:=by
  rw [←Fintype.card_congr (Sym.equivNatSumOfFintype β m),Sym.card_sym_eq_choose]
theorem bin_count(r:α→ℕ):Fintype.card (Bins r)=Fintype.card α+markedTotal r:=by
  rw [Fintype.card_sigma]
  simp [sum_add_distrib,markedTotal,add_comm]

theorem mark_card_at (r:α→ℕ)(m:ℕ)(p:Eligible r m)(i:α):
    Fintype.card (Comp (Fin (r i+1)) (p.val.val i-r i))=(p.val.val i).choose (r i):=by
  rw [comp_count,Fintype.card_fin,show r i+1+(p.val.val i-r i)-1=p.val.val i by have H:=p.prop i;omega]
  exact Nat.choose_symm (p.prop i)

theorem exact_eligible(r:α→ℕ)(m:ℕ):
    (∑p:Eligible r m,∏i,(p.val.val i).choose (r i))=
      (Fintype.card α+markedTotal r+m-1).choose m:=by
  have H:=Fintype.card_congr (markingEquiv r m)
  rw [comp_count,bin_count,Fintype.card_sigma] at H
  simp only [Fintype.card_pi,mark_card_at] at H
  exact H.symm
theorem exact_comp (r:α→ℕ)(m:ℕ):
    (∑p:Comp α (m+markedTotal r),∏i,(p.val i).choose (r i))=
      (Fintype.card α+markedTotal r+m-1).choose m:=by
  rw [←exact_eligible r m]
  let f:Comp α (m+markedTotal r)→ℕ:=fun p↦∏i,(p.val i).choose (r i)
  change (∑p:Comp α (m+markedTotal r),f p)=(∑p:Eligible r m,f p.val)
  unfold Eligible
  rw [←Finset.subtype_univ (fun p:Comp α (m+markedTotal r)↦∀i,r i≤p.val i),Finset.sum_subtype_eq_sum_filter]
  rw [sum_filter]
  apply sum_congr rfl;intro p _
  split_ifs with H
  · rfl
  · have E:∃i,¬r i≤p.val i:=not_forall.mp H
    obtain ⟨i,J⟩:=E
    have Z:(p.val i).choose (r i)=0:=Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge J)
    have F:(∏j:α,(p.val j).choose (r j))=0:=prod_eq_zero (mem_univ i) Z
    -- The whole product is zero if even one marked occupation is absent.
    exact F

theorem all_occupation_moments (r:α→ℕ)(m:ℕ):
    (∑p:Sym α (m+markedTotal r),∏i,(p.val.count i).choose (r i))=
      (Fintype.card α+markedTotal r+m-1).choose m:=by
  rw [←exact_comp r m]
  exact Fintype.sum_equiv (Sym.equivNatSumOfFintype α _) _ _
    (fun p↦by simp)
theorem occupation_moments (r:α→ℕ)(k:ℕ):
    (∑p:Sym α k,∏i,(p.val.count i).choose (r i))=
      if markedTotal r≤k then (Fintype.card α+k-1).choose (k-markedTotal r) else 0:=by
  by_cases H:markedTotal r≤k
  · have E:=all_occupation_moments r (k-markedTotal r)
    rw [Nat.sub_add_cancel H] at E
    rw [if_pos H,show Fintype.card α+markedTotal r+(k-markedTotal r)-1=Fintype.card α+k-1 by omega] at *
    exact E
  · rw [if_neg H]
    apply sum_eq_zero;intro p _
    have E:∃i,¬r i≤p.val.count i:=by
      by_contra! Z
      have J:markedTotal r≤(∑i,p.val.count i):=sum_le_sum (fun i _↦Z i)
      rw [Multiset.sum_count_eq_card (s:=univ) (m:=p.val) (fun _ _↦mem_univ _),p.prop] at J
      exact H J
    obtain ⟨i,J⟩:=E
    exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge J))
#print axioms occupation_moments
#print axioms markingEquiv
#print axioms exact_eligible
end AdS5CFT4.Localization.SymmetricOccupationFactorial
