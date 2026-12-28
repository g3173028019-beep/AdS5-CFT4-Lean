import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Actual flavor-preserving cyclic alignment fiber for the
two daughter cycles. The first contains a unique X anchor
(and optionally its Y partner); the second contains only Z.
A commuting Wick relabeling must fix all sites of the first
cycle, while the vacuum cycle has one independent cyclic
shift. This gives exactly J₂ possible color sewings, not an
assumed vacuum combinatorial factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm
open scoped Classical
abbrev DaughterSites(a b:ℕ):=Fin (a+1) ⊕ Fin (b+1)

def daughterRotation(a b:ℕ):Equiv.Perm (DaughterSites a b):=
  Equiv.sumCongr (finRotate (a+1)) (finRotate (b+1))

def daughterFlavor {a b:ℕ}(j:Fin (a+1)):DaughterSites a b→Fin 3:=
  Sum.elim (fun i=>if i=0 then 1 else if i=j then 2 else 0) (fun _=>0)

def Alignment {a b:ℕ}(j:Fin (a+1)):Type :=
  {p:Equiv.Perm (DaughterSites a b)//Commute p (daughterRotation a b) ∧ daughterFlavor j∘p=daughterFlavor j}

theorem rotate_zero_pow {a:ℕ}(i:Fin (a+1)):((finRotate (a+1))^i.val) 0=i:=by
  have H:finCycle i=(finRotate (a+1))^i.val:=by
    ext x
    rw [coe_pow,finCycle_eq_finRotate_iterate]
  rw [←H,finCycle_apply,zero_add]

theorem daughter_pow(a b k:ℕ):
    daughterRotation a b^k=Equiv.sumCongr (finRotate (a+1)^k) (finRotate (b+1)^k):=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ,ih,daughterRotation,sumCongr_mul,pow_succ,pow_succ]

theorem rotate_left_zero(a b:ℕ)(i:Fin (a+1)):
    (daughterRotation a b^i.val) (Sum.inl 0)=Sum.inl i:=by
  rw [daughter_pow,Equiv.sumCongr_apply]
  change Sum.inl ((finRotate (a+1)^i.val) 0)=Sum.inl i
  rw [rotate_zero_pow]

theorem rotate_right_zero(a b:ℕ)(i:Fin (b+1)):
    (daughterRotation a b^i.val) (Sum.inr 0)=Sum.inr i:=by
  rw [daughter_pow,Equiv.sumCongr_apply]
  change Sum.inr ((finRotate (b+1)^i.val) 0)=Sum.inr i
  rw [rotate_zero_pow]

theorem anchor_unique {a b:ℕ}(j:Fin (a+1))(s:DaughterSites a b):
    daughterFlavor j s=1↔s=Sum.inl 0:=by
  cases s with
  | inl i=>by_cases E:i=0 <;>simp [daughterFlavor,E] <;>split_ifs <;>decide
  | inr i=>simp [daughterFlavor]

theorem alignment_fixes_left {a b:ℕ}(j:Fin (a+1))(p:Alignment (b:=b) j)(i:Fin (a+1)):
    p.val (Sum.inl i)=Sum.inl i:=by
  have A:p.val (Sum.inl 0)=Sum.inl 0:=by
    apply (anchor_unique j _).mp
    have E:=congrFun p.property.2 (Sum.inl 0:DaughterSites a b)
    exact E.trans (by simp [daughterFlavor,Function.comp_def])
  have H:=congrArg (fun q:Equiv.Perm (DaughterSites a b)=>q (Sum.inl 0))
    (p.property.1.pow_right i.val).eq
  simp only [mul_apply,rotate_left_zero,A] at H
  exact H

theorem alignment_right {a b:ℕ}(j:Fin (a+1))(p:Alignment (b:=b) j)(i:Fin (b+1)):
    ∃k:Fin (b+1),p.val (Sum.inr i)=Sum.inr k:=by
  cases E:p.val (Sum.inr i) with
  | inl k=>
    have H:p.val (Sum.inl k)=Sum.inl k:=alignment_fixes_left j p k
    have B:=p.val.injective (E.trans H.symm)
    cases B
  | inr k=>exact ⟨k,rfl⟩

noncomputable def shiftRead {a b:ℕ}(j:Fin (a+1))(p:Alignment (b:=b) j):Fin (b+1):=
  Classical.choose (alignment_right j p 0)

theorem shift_read_spec {a b:ℕ}(j:Fin (a+1))(p:Alignment (b:=b) j):
    p.val (Sum.inr 0)=Sum.inr (shiftRead j p):=Classical.choose_spec (alignment_right j p 0)

theorem alignment_right_determined {a b:ℕ}(j:Fin (a+1))(p:Alignment (b:=b) j)(i:Fin (b+1)):
    p.val (Sum.inr i)=(daughterRotation a b^i.val) (Sum.inr (shiftRead j p)):=by
  have H:=congrArg (fun q:Equiv.Perm (DaughterSites a b)=>q (Sum.inr 0))
    (p.property.1.pow_right i.val).eq
  simp only [mul_apply,rotate_right_zero,shift_read_spec] at H
  exact H

theorem alignment_shift_bijective {a b:ℕ}(j:Fin (a+1)):
    Function.Bijective (shiftRead (b:=b) j):=by
  constructor
  · intro p q E
    apply Subtype.ext
    apply Equiv.ext
    intro i
    cases i with
    | inl i=>rw [alignment_fixes_left,alignment_fixes_left]
    | inr i=>rw [alignment_right_determined,alignment_right_determined,E]
  · intro k
    let p:Equiv.Perm (DaughterSites a b):=Equiv.sumCongr 1 (finRotate (b+1)^k.val)
    have C:Commute p (daughterRotation a b):=by
      unfold p daughterRotation Commute SemiconjBy
      rw [sumCongr_mul,sumCongr_mul,one_mul,mul_one,(Commute.refl (finRotate (b+1))).pow_left k.val |>.eq]
    have F:daughterFlavor j∘p=daughterFlavor j:=by
      funext i
      cases i <;>rfl
    let q:Alignment (b:=b) j:=⟨p,C,F⟩
    refine ⟨q,?_⟩
    apply Sum.inr_injective
    rw [←shift_read_spec]
    change p (Sum.inr 0)=Sum.inr k
    unfold p
    rw [Equiv.sumCongr_apply]
    change Sum.inr ((finRotate (b+1)^k.val) 0)=Sum.inr k
    rw [rotate_zero_pow]

noncomputable instance alignmentFintype {a b:ℕ}(j:Fin (a+1)):Fintype (Alignment (b:=b) j):=by
  classical
  unfold Alignment
  infer_instance

theorem alignment_count {a b:ℕ}(j:Fin (a+1)):
    Fintype.card (Alignment (b:=b) j)=b+1:=by
  classical
  rw [Fintype.card_congr (Equiv.ofBijective (shiftRead j) (alignment_shift_bijective j)),Fintype.card_fin]

#print axioms alignment_fixes_left
#print axioms alignment_count
end AdS5CFT4.Perturbative.BMNFreeSplit
