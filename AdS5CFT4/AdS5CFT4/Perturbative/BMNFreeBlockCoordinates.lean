import AdS5CFT4.Perturbative.BMNFreeArcCoordinates
import AdS5CFT4.Perturbative.BMNFreeVacuumBlock

/-! A genuine finite word with a nonempty vacuum block
inserted into the impurity-carrying daughter. Its canonical
left coordinates skip precisely K consecutive sites; its
right coordinates cover precisely those sites. All maps
are explicit equivalences of the actual finite trace
color labels, not approximate continuum coordinates. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm
open scoped Classical

abbrev WordSites(a b:ℕ):=Fin ((a+1)+(b+1))

def blockLeft {a b s:ℕ}(i:Fin (a+1)):WordSites a b:=
  ⟨if i.val<s then i.val else i.val+(b+1),by split_ifs <;>omega⟩
def blockRight {a b s:ℕ}(S:s≤a+1)(j:Fin (b+1)):WordSites a b:=
  ⟨s+j.val,by omega⟩
def blockCoordinates {a b s:ℕ}(S:s≤a+1):DaughterSites a b≃WordSites a b:=
  Equiv.ofBijective (Sum.elim (blockLeft (s:=s) (b:=b)) (blockRight S)) (by
    constructor
    · intro i j E
      cases i with
      | inl i=>
        cases j with
        | inl j=>
          apply congrArg Sum.inl
          apply Fin.ext
          have W:=congrArg Fin.val E
          change (if i.val<s then i.val else i.val+(b+1))=
            (if j.val<s then j.val else j.val+(b+1)) at W
          split_ifs at W <;>omega
        | inr j=>
          have W:=congrArg Fin.val E
          change (if i.val<s then i.val else i.val+(b+1))=s+j.val at W
          split_ifs at W <;>omega
      | inr i=>
        cases j with
        | inl j=>
          have W:=congrArg Fin.val E
          change s+i.val=(if j.val<s then j.val else j.val+(b+1)) at W
          split_ifs at W <;>omega
        | inr j=>
          apply congrArg Sum.inr
          apply Fin.ext
          have W:=congrArg Fin.val E
          change s+i.val=s+j.val at W
          omega
    · intro x
      by_cases A:x.val<s
      · refine ⟨Sum.inl ⟨x.val,by omega⟩,?_⟩
        apply Fin.ext
        change (if x.val<s then x.val else x.val+(b+1))=x.val
        rw [if_pos A]
      · by_cases B:x.val<s+(b+1)
        · refine ⟨Sum.inr ⟨x.val-s,by omega⟩,?_⟩
          apply Fin.ext
          change s+(x.val-s)=x.val
          omega
        · refine ⟨Sum.inl ⟨x.val-(b+1),by omega⟩,?_⟩
          apply Fin.ext
          change (if x.val-(b+1)<s then x.val-(b+1) else x.val-(b+1)+(b+1))=x.val
          rw [if_neg (by omega)]
          omega)

theorem block_left_val {a b s:ℕ}(S:s≤a+1)(i:Fin (a+1)):
    (blockCoordinates (b:=b) S (Sum.inl i)).val=
      if i.val<s then i.val else i.val+(b+1):=rfl
theorem block_right_val {a b s:ℕ}(S:s≤a+1)(i:Fin (b+1)):
    (blockCoordinates S (Sum.inr i)).val=s+i.val:=rfl

def cutStart {a b s:ℕ}(S:s≤a+1):WordSites a b:=⟨s,by omega⟩
def cutEnd {a b s:ℕ}(S:s≤a+1):WordSites a b:=
  ⟨if s=a+1 then 0 else s+(b+1),by split_ifs <;>omega⟩

theorem physical_block_distinct {a b s:ℕ}(A:0 < s)(S:s≤a+1):
    cutStart (b:=b) S≠cutEnd S:=by
  intro E
  have W:=congrArg Fin.val E
  change s=(if s=a+1 then 0 else s+(b+1)) at W
  split_ifs at W <;>omega

theorem actual_block_flavors {a b s:ℕ}(S:s≤a+1)(P:0 < s)
    (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (H:(if j.val<s then j.val else j.val+(b+1))=L+1):
    daughterFlavor j=parentLetter L∘(fun p=>(blockCoordinates (b:=b) S p).val):=by
  funext p
  cases p with
  | inl i=>
    rw [Function.comp_apply,block_left_val,daughterFlavor,Sum.elim_inl,parentLetter]
    by_cases F:i=0
    · subst i;simp [P]
    · have U:0 < i.val:=by
        by_contra E
        exact F (Fin.ext (by simpa using (show i.val=0 by omega)))
      by_cases W:i=j
      · subst i
        rw [if_neg F,if_pos rfl,H,if_neg (by omega),if_pos rfl]
      · rw [if_neg F,if_neg W]
        have U₁:(if i.val<s then i.val else i.val+(b+1))≠0:=by split_ifs <;>omega
        have U₂:(if i.val<s then i.val else i.val+(b+1))≠L+1:=by
          intro E
          have T:i.val≠j.val:=fun K=>W (Fin.ext K)
          split_ifs at E H <;>omega
        rw [if_neg U₁,if_neg U₂]
  | inr i=>
    rw [daughterFlavor,Sum.elim_inr,Function.comp_apply,block_right_val,parentLetter]
    rw [if_neg (by omega),if_neg (by split_ifs at H <;>omega)]

#print axioms blockCoordinates
#print axioms actual_block_flavors
end AdS5CFT4.Perturbative.BMNFreeSplit
