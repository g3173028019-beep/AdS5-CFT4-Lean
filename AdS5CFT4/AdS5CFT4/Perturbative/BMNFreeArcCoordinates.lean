import AdS5CFT4.Perturbative.BMNFreeArcCut
import AdS5CFT4.Perturbative.BMNFreeCutFiber

/-! Actual canonical coordinate map of two disjoint
daughter arcs. The coordinates are the literal list
positions, a bijection onto the parent color labels.
Conjugating child rotations in these coordinates gives
the original cyclic list wiring. Hence whenever the
actual two arc flavors match the canonical daughter
word, the compatible Wick relabeling needed for the
cyclic-fiber theorem is explicitly constructed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm List
open AdS5CFT4.Protected.ColorLoops
open scoped Classical
variable {n a b:ℕ}

def arcCoordinates (l r:List (Fin n))(HL:l.length=a+1)(HR:r.length=b+1)
    (N:(l++r).Nodup)(All:∀i:Fin n,i∈l++r):DaughterSites a b≃Fin n:=
  Equiv.ofBijective
    (Sum.elim (fun i:Fin (a+1)=>l[i.val]'(by rw [HL];exact i.isLt))
      (fun i:Fin (b+1)=>r[i.val]'(by rw [HR];exact i.isLt))) (by
    have D:=List.nodup_append'.mp N
    constructor
    · intro i j E
      cases i with
      | inl i=>
        cases j with
        | inl j=>
          apply congrArg Sum.inl
          apply Fin.ext
          exact (D.1.getElem_inj_iff).mp E
        | inr j=>
          exfalso
          have H₁:l[i.val]'(by rw [HL];exact i.isLt)∈l:=List.getElem_mem _
          have H₂:r[j.val]'(by rw [HR];exact j.isLt)∈r:=List.getElem_mem _
          change l[i.val] = r[j.val] at E
          exact D.2.2 H₁ (E.symm ▸ H₂)
      | inr i=>
        cases j with
        | inl j=>
          exfalso
          have H₁:l[j.val]'(by rw [HL];exact j.isLt)∈l:=List.getElem_mem _
          have H₂:r[i.val]'(by rw [HR];exact i.isLt)∈r:=List.getElem_mem _
          change r[i.val] = l[j.val] at E
          exact D.2.2 H₁ (E ▸ H₂)
        | inr j=>
          apply congrArg Sum.inr
          apply Fin.ext
          exact (D.2.1.getElem_inj_iff).mp E
    · intro i
      rcases List.mem_append.mp (All i) with M|M
      · obtain ⟨k,H,E⟩:=List.getElem_of_mem M
        exact ⟨Sum.inl ⟨k,by rwa [←HL]⟩,E⟩
      · obtain ⟨k,H,E⟩:=List.getElem_of_mem M
        exact ⟨Sum.inr ⟨k,by rwa [←HR]⟩,E⟩)

theorem arcCoordinates_left (l r:List (Fin n))(HL:l.length=a+1)(HR:r.length=b+1)
    (N:(l++r).Nodup)(All:∀i:Fin n,i∈l++r)(i:Fin (a+1)):
    arcCoordinates l r HL HR N All (Sum.inl i)=l[i.val]'(by rw [HL];exact i.isLt):=rfl

theorem arcCoordinates_right (l r:List (Fin n))(HL:l.length=a+1)(HR:r.length=b+1)
    (N:(l++r).Nodup)(All:∀i:Fin n,i∈l++r)(i:Fin (b+1)):
    arcCoordinates l r HL HR N All (Sum.inr i)=r[i.val]'(by rw [HR];exact i.isLt):=rfl

theorem rotate_index {a:ℕ}(i:Fin (a+1)):
    (finRotate (a+1) i).val=(i.val+1)%(a+1):=by
  rw [coe_finRotate]
  by_cases H:i=Fin.last a
  · subst i;simp
  · rw [if_neg H,Nat.mod_eq_of_lt]
    have E:i.val<a:=Fin.val_lt_last H
    omega

theorem arcCoordinates_wiring (l r:List (Fin n))(HL:l.length=a+1)(HR:r.length=b+1)
    (N:(l++r).Nodup)(All:∀i:Fin n,i∈l++r):
    (arcCoordinates l r HL HR N All).permCongr (daughterRotation a b)=l.formPerm*r.formPerm:=by
  let e:=arcCoordinates l r HL HR N All
  have D:=List.nodup_append'.mp N
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩:=e.surjective x
  rw [Equiv.permCongr_def]
  change e (daughterRotation a b (e.symm (e i))) = l.formPerm (r.formPerm (e i))
  rw [e.symm_apply_apply]
  cases i with
  | inl i=>
    have E:e (Sum.inl i)=l[i.val]'(by rw [HL];exact i.isLt):=rfl
    rw [E]
    have NL:l[i.val]'(by rw [HL];exact i.isLt)∉r:=D.2.2 (List.getElem_mem _)
    rw [List.formPerm_apply_of_notMem NL,List.formPerm_apply_getElem _ D.1]
    change e (Sum.inl (finRotate (a+1) i))=_
    rw [arcCoordinates_left]
    apply D.1.getElem_inj_iff.mpr
    rw [rotate_index,HL]
  | inr i=>
    have E:e (Sum.inr i)=r[i.val]'(by rw [HR];exact i.isLt):=rfl
    rw [E,List.formPerm_apply_getElem _ D.2.1]
    have NR:r[(i.val+1)%r.length]'(Nat.mod_lt _ (by omega))∉l:=
      fun H=>D.2.2 H (List.getElem_mem _)
    rw [List.formPerm_apply_of_notMem NR]
    change e (Sum.inr (finRotate (b+1) i))=_
    rw [arcCoordinates_right]
    apply D.2.1.getElem_inj_iff.mpr
    rw [rotate_index,HR]

def explicitCutRelabel {a b:ℕ}(j:Fin (a+1))
    (eCut eChild:DaughterSites a b≃Fin n)(s:Equiv.Perm (Fin n))(u v:Fin n)
    (W:eCut.permCongr (daughterRotation a b)=Equiv.swap u v*s):
    FixedCutFiber (daughterFlavor j∘eChild.symm) (daughterFlavor j∘eCut.symm) s
      (eChild.permCongr (daughterRotation a b)) u v:=by
  let p:=eCut.symm.trans eChild
  refine ⟨p,?_,?_⟩
  · funext x;simp [p,Function.comp_def]
  · have E:p⁻¹*(eChild.permCongr (daughterRotation a b))*p=eCut.permCongr (daughterRotation a b):=by
      apply Equiv.ext
      intro x
      simp [p,Equiv.permCongr_def,Equiv.Perm.mul_apply]
    unfold loopPerm
    rw [E,W,mul_assoc,mul_inv_cancel,mul_one]

theorem actual_canonical_arc_fiber {a b:ℕ}(j:Fin (a+1))
    (eCut eChild:DaughterSites a b≃Fin n)(s:Equiv.Perm (Fin n))(u v:Fin n)
    (W:eCut.permCongr (daughterRotation a b)=Equiv.swap u v*s):
    Fintype.card (FixedCutFiber (daughterFlavor j∘eChild.symm) (daughterFlavor j∘eCut.symm) s
      (eChild.permCongr (daughterRotation a b)) u v)=b+1:=
  actual_cut_fiber_multiplicity j eChild _ s u v (explicitCutRelabel j eCut eChild s u v W)

#print axioms arcCoordinates_wiring
#print axioms actual_canonical_arc_fiber
end AdS5CFT4.Perturbative.BMNFreeSplit
