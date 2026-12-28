import AdS5CFT4.Localization.SymmetricCharacter
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Intervals
/-! # Exact occupation tails of a finite symmetric representation
Every state in the true Symᵏ multiset alphabet appears once. For a
specified colour i, the occupation-at-least-r subset is in bijection
with the original Sym^(k−r) alphabet, removing r indistinguishable
copies. For two distinct colours the two thresholds remove their
sum. These are actual finite types, not a classical multinomial
distribution of distinguishable particles.
-/
open Finset Multiset
noncomputable section
namespace AdS5CFT4.Localization.SymmetricOccupationTail
open SymmetricCharacter

abbrev above {N k:ℕ}(i:Fin N)(r:ℕ):Type:={p:Sym (Fin N) k // r≤p.val.count i}

def removed {N k r:ℕ}{i:Fin N}(p:above (k:=k) i r):Sym (Fin N) (k-r):=
  ⟨p.val.val-replicate r i,by
    have H:replicate r i≤p.val.val:=le_count_iff_replicate_le.mp p.prop
    rw [card_sub H,card_replicate,p.val.prop]⟩

def appended {N k r:ℕ}{i:Fin N}(R:r≤k)(p:Sym (Fin N) (k-r)):above (k:=k) i r:=
  ⟨⟨p.val+replicate r i,by rw [card_add,card_replicate,p.prop,Nat.sub_add_cancel R]⟩,by
    simp [count_add,count_replicate]⟩

def tailEquiv {N k r:ℕ}(i:Fin N)(R:r≤k):above (k:=k) i r ≃ Sym (Fin N) (k-r) where
  toFun:=removed
  invFun:=appended R
  left_inv p:=by
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val-replicate r i+replicate r i=p.val.val
    exact Multiset.add_sub_cancel (le_count_iff_replicate_le.mp p.prop)
  right_inv p:=by
    apply Subtype.ext
    change p.val+replicate r i-replicate r i=p.val
    exact Multiset.add_sub_cancel_right

theorem tail_card {N k r:ℕ}(i:Fin N)(R:r≤k):
    ((univ:Finset (Sym (Fin N) k)).filter (fun p ↦r≤p.val.count i)).card=dim N (k-r):=by
  have H:=Fintype.card_congr (tailEquiv i R)
  unfold dim
  rw [←Fintype.card_subtype]
  exact H

theorem count_le {N k:ℕ}(i:Fin N)(p:Sym (Fin N) k):p.val.count i≤k:=by
  exact (count_le_card i p.val).trans_eq p.prop

theorem tail_empty {N k r:ℕ}(i:Fin N)(R:k<r):
    ((univ:Finset (Sym (Fin N) k)).filter (fun p ↦r≤p.val.count i))=∅:=by
  apply filter_eq_empty_iff.mpr
  intro p _ H
  exact (not_le_of_gt R) (H.trans (count_le i p))

abbrev aboveTwo {N k:ℕ}(i j:Fin N)(r s:ℕ):Type:=
  {p:Sym (Fin N) k // r≤p.val.count i ∧ s≤p.val.count j}

def twoStep {N k r s:ℕ}{i j:Fin N}(J:i≠j)(R:r≤k):
    aboveTwo (k:=k) i j r s ≃ above (k:=k-r) j s where
  toFun p:=⟨removed (⟨p.val,p.prop.1⟩:above (k:=k) i r),by
    change s≤count j (p.val.val-replicate r i)
    rw [count_sub,count_replicate]
    simp [J]
    exact p.prop.2⟩
  invFun p:=⟨(appended R (i:=i) p.val).val,by
    refine ⟨(appended R (i:=i) p.val).prop,?_⟩
    change s≤count j (p.val.val+replicate r i)
    rw [count_add,count_replicate]
    simp [J]
    exact p.prop⟩
  left_inv p:=by
    apply Subtype.ext
    exact congrArg (fun x:above (k:=k) i r ↦x.val) ((tailEquiv i R).left_inv (⟨p.val,p.prop.1⟩:above (k:=k) i r))
  right_inv p:=by
    apply Subtype.ext
    exact (tailEquiv i R).right_inv p.val

theorem two_tail_card {N k r s:ℕ}(i j:Fin N)(J:i≠j)(R:r+s≤k):
    ((univ:Finset (Sym (Fin N) k)).filter (fun p ↦r≤p.val.count i ∧ s≤p.val.count j)).card=dim N (k-r-s):=by
  have R1:r≤k:=by omega
  have R2:s≤k-r:=by omega
  have H:=Fintype.card_congr ((twoStep J R1).trans (tailEquiv j R2))
  unfold dim
  rw [←Fintype.card_subtype]
  exact H

theorem dim_multi(N k:ℕ):dim N k=Nat.multichoose N k:=by
  unfold dim
  rw [Sym.card_sym_eq_multichoose,Fintype.card_fin]

theorem cumulative_dim(N m:ℕ):
    (∑j∈range (m+1),dim N j)=dim (N+1) m:=by
  induction m with
  | zero=>simp [dim_multi,Nat.multichoose_zero_right]
  | succ m ih=>
    rw [show m.succ+1=m+1+1 by rfl,sum_range_succ,ih]
    simp only [dim_multi]
    rw [Nat.multichoose_succ_succ]
    omega

#print axioms tail_card
#print axioms two_tail_card
#print axioms cumulative_dim
end AdS5CFT4.Localization.SymmetricOccupationTail
