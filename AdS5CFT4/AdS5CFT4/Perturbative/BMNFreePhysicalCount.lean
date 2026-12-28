import AdS5CFT4.Perturbative.BMNFreePhysicalConverse
import AdS5CFT4.Perturbative.BMNFreePhysicalWitness

/-! Complete exact finite-length leading free Wick count.
The physical start index (start=i+1) is in bijection with
the entire set of compatible relative transpositions.
The compatibility direction is constructive, while the
other direction uses the actual anchored-cycle argument.
Thus the two-gap multiplicities are exhaustive. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm Finset
open scoped Classical

variable {a b:ℕ}
abbrev GapSites (j:Fin (a+1))(b L:ℕ):Type:=
  {i:Fin (a+1)//(if j.val < i.val+1 then j.val else j.val+(b+1))=L+1}

abbrev PhysicalCuts (j:Fin (a+1))(eChild:DaughterSites a b≃WordSites a b)(L:ℕ):Type:=
  {q:Equiv.Perm (WordSites a b)//q.IsSwap ∧ Nonempty
    (RelativeFiber (daughterFlavor j∘eChild.symm) (fun i=>parentLetter L i.val)
      (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b)) q)}

def exact_start_equiv (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (eChild:DaughterSites a b≃WordSites a b):GapSites j b L≃PhysicalCuts j eChild L:=
  Equiv.ofBijective (fun i=>
    let S:i.val.val+1≤a+1:=by omega
    ⟨Equiv.swap (cutStart (b:=b) S) (cutEnd S),⟨
      ⟨_,_,physical_block_distinct (by omega) S,rfl⟩,
      actual_block_compatible S (by omega) j J L i.property eChild⟩⟩) (by
    constructor
    · intro i j E
      apply Subtype.ext
      apply Fin.ext
      have H:=congrArg Subtype.val E
      have S:=physical_cut_injective (by omega:i.val.val+1≤a+1)
        (by omega:j.val.val+1≤a+1) (by omega) (by omega) H
      omega
    · intro q
      obtain ⟨s,S,P,H,E⟩:=no_extra_physical_cut q.property.1 j J L eChild
        (Classical.choice q.property.2)
      let i:Fin (a+1):=⟨s-1,by omega⟩
      have X:i.val+1=s:=by dsimp [i];omega
      have G:(if j.val < i.val+1 then j.val else j.val+(b+1))=L+1:=by rw [X];exact E
      refine ⟨⟨i,G⟩,Subtype.ext ?_⟩
      let C:i.val+1≤a+1:=by omega
      change Equiv.swap (cutStart (b:=b) C) (cutEnd C)=q.val
      have U:cutStart (b:=b) C=cutStart S:=Fin.ext X
      have V:cutEnd (b:=b) C=cutEnd S:=by
        apply Fin.ext
        change (if i.val+1=a+1 then 0 else i.val+1+(b+1))=
          (if s=a+1 then 0 else s+(b+1))
        rw [X]
      rw [U,V]
      exact H.symm)

theorem compatible_count_actual (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (eChild:DaughterSites a b≃WordSites a b):
    compatibleCuts j eChild (fun i=>parentLetter L i.val) (finRotate ((a+1)+(b+1)))=
      Fintype.card (GapSites j b L):=by
  unfold compatibleCuts
  have E:Fintype.card (PhysicalCuts j eChild L)=
      ∑q:Equiv.Perm (WordSites a b),if q.IsSwap ∧ Nonempty
        (RelativeFiber (daughterFlavor j∘eChild.symm) (fun i=>parentLetter L i.val)
          (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b)) q)
        then 1 else 0:=by
    simp [PhysicalCuts,Fintype.card_subtype]
  rw [←E]
  exact Fintype.card_congr (exact_start_equiv j J L eChild).symm

def firstGapEquiv (j:Fin (a+1))(b:ℕ)(J:0 < j.val):
    GapSites j b (j.val+b)≃Fin j.val where
  toFun i:=⟨i.val.val,by
    have H:=i.property
    split_ifs at H <;>omega⟩
  invFun i:=⟨⟨i.val,by omega⟩,by
    change (if j.val < i.val+1 then j.val else j.val+(b+1))=j.val+b+1
    rw [if_neg (by omega)];omega⟩
  left_inv i:=Subtype.ext (Fin.ext rfl)
  right_inv i:=Fin.ext rfl

def secondGapEquiv (j:Fin (a+1))(b:ℕ)(J:0 < j.val):
    GapSites j b (j.val-1)≃Fin (a+1-j.val) where
  toFun i:=⟨i.val.val-j.val,by
    have H:=i.property
    split_ifs at H <;>omega⟩
  invFun i:=⟨⟨i.val+j.val,by omega⟩,by
    change (if j.val < i.val+j.val+1 then j.val else j.val+(b+1))=j.val-1+1
    rw [if_pos (by omega)];omega⟩
  left_inv i:=by
    apply Subtype.ext
    apply Fin.ext
    have H:=i.property
    change i.val.val-j.val+j.val=i.val.val
    split_ifs at H <;>omega
  right_inv i:=by apply Fin.ext;change i.val+j.val-j.val=i.val;omega

theorem actual_first_gap_count (j:Fin (a+1))(J:0 < j.val)
    (eChild:DaughterSites a b≃WordSites a b):
    cutCount (daughterFlavor j∘eChild.symm) (fun i=>parentLetter (j.val+b) i.val)
      (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b))=(b+1)*j.val:=by
  rw [actual_cut_multiplicity,compatible_count_actual j J]
  rw [Fintype.card_congr (firstGapEquiv j b J),Fintype.card_fin]

theorem actual_second_gap_count (j:Fin (a+1))(J:0 < j.val)
    (eChild:DaughterSites a b≃WordSites a b):
    cutCount (daughterFlavor j∘eChild.symm) (fun i=>parentLetter (j.val-1) i.val)
      (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b))=(b+1)*(a+1-j.val):=by
  rw [actual_cut_multiplicity,compatible_count_actual j J]
  rw [Fintype.card_congr (secondGapEquiv j b J),Fintype.card_fin]

theorem actual_other_gap_zero (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (F:L≠j.val+b)(G:L≠j.val-1)
    (eChild:DaughterSites a b≃WordSites a b):
    cutCount (daughterFlavor j∘eChild.symm) (fun i=>parentLetter L i.val)
      (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b))=0:=by
  rw [actual_cut_multiplicity,compatible_count_actual j J]
  have E:IsEmpty (GapSites j b L):=⟨fun i=>by
    have H:=i.property
    split_ifs at H <;>omega⟩
  rw [Fintype.card_eq_zero_iff.mpr E,mul_zero]

#print axioms exact_start_equiv
#print axioms actual_first_gap_count
#print axioms actual_second_gap_count
#print axioms actual_other_gap_zero
end AdS5CFT4.Perturbative.BMNFreeSplit
