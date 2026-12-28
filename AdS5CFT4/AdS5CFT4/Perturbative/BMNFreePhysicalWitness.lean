import AdS5CFT4.Perturbative.BMNFreeBlockWiring

/-! Every start of either physically counted pure-Z gap
gives an actual compatible single-to-double Wick cut,
for the original canonical two-impurity words. Distinct
starts give distinct relative transpositions, including
the cyclic boundary x=0. No assumption about the loop
order or leading color is used in constructing witnesses. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm

theorem physical_cut_injective {a b s t:ℕ}(S:s≤a+1)(T:t≤a+1)(P:0 < s)(Q:0 < t)
    (E:Equiv.swap (cutStart (b:=b) S) (cutEnd S)=
      Equiv.swap (cutStart (b:=b) T) (cutEnd T)):s=t:=by
  have H:=congrArg (fun p:Equiv.Perm (WordSites a b)=>
    (p (cutStart (b:=b) S)).val) E
  rw [Equiv.swap_apply_left,swap_val] at H
  change (if s=a+1 then 0 else s+(b+1)) =
    if s=t then (if t=a+1 then 0 else t+(b+1))
    else if s=(if t=a+1 then 0 else t+(b+1)) then t else s at H
  by_contra W
  simp only [W,if_false] at H
  have U:(if s=a+1 then 0 else s+(b+1))≠s:=by split_ifs <;>omega
  by_cases V:t=a+1
  · simp [V,show s≠0 by omega] at H
    exact U H
  · rw [if_neg V] at H
    by_cases R:s=t+(b+1)
    · rw [if_pos R] at H
      split_ifs at H <;>omega
    · rw [if_neg R] at H
      exact U H

theorem first_gap_actual_witness {J₁ b k s:ℕ}(K:k≤J₁)
    (V:s∈firstStarts J₁ k (b+1))
    (eChild:DaughterSites (J₁+1) b≃WordSites (J₁+1) b):
    ∃S:s≤(J₁+1)+1,
      Nonempty (FixedCutFiber
        (daughterFlavor (⟨k+1,by omega⟩:Fin ((J₁+1)+1))∘eChild.symm)
        (fun i=>parentLetter (k+(b+1)) i.val) (finRotate (((J₁+1)+1)+(b+1)))
        (eChild.permCongr (daughterRotation (J₁+1) b))
        (cutStart (b:=b) S) (cutEnd S)):=by
  rw [first_starts_exact K,Finset.mem_Icc] at V
  have S:s≤(J₁+1)+1:=by omega
  refine ⟨S,actual_block_compatible S (by omega) _ (by simp) _ ?_ eChild⟩
  change (if k+1<s then k+1 else k+1+(b+1))=k+(b+1)+1
  rw [if_neg (by omega)]
  omega

theorem second_gap_actual_witness {J₁ b k s:ℕ}(K:k≤J₁)
    (V:s∈secondStarts J₁ k (b+1))
    (eChild:DaughterSites (J₁+1) b≃WordSites (J₁+1) b):
    ∃S:s≤(J₁+1)+1,
      Nonempty (FixedCutFiber
        (daughterFlavor (⟨k+1,by omega⟩:Fin ((J₁+1)+1))∘eChild.symm)
        (fun i=>parentLetter k i.val) (finRotate (((J₁+1)+1)+(b+1)))
        (eChild.permCongr (daughterRotation (J₁+1) b))
        (cutStart (b:=b) S) (cutEnd S)):=by
  rw [second_starts_exact K (by omega),Finset.mem_Icc] at V
  have S:s≤(J₁+1)+1:=by omega
  refine ⟨S,actual_block_compatible S (by omega) _ (by simp) _ ?_ eChild⟩
  change (if k+1<s then k+1 else k+1+(b+1))=k+1
  rw [if_pos (by omega)]

#print axioms physical_cut_injective
#print axioms first_gap_actual_witness
#print axioms second_gap_actual_witness
end AdS5CFT4.Perturbative.BMNFreeSplit
