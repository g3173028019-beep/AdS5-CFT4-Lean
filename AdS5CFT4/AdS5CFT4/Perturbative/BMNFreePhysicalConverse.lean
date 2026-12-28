import AdS5CFT4.Perturbative.BMNFreeAllSwapBlocks
import AdS5CFT4.Perturbative.BMNFreeCutEnumeration

/-! Exclude additional leading physical Wick swaps.
Every relative swap defines two literal parent arcs;
the one not containing X has initially unknown length.
The actual compatible Wick bijection intertwines that
rotation with the physical daughter and preserves the
unique X anchor. Hence both cycle lengths and all left
positions are forced; in particular Y's position fixes
which one of the two physical gaps contains the vacuum
block. No assumedplanar placement enumeration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm
open AdS5CFT4.Protected.ColorLoops
open scoped Classical

variable {a b:ℕ}

theorem corresponding_block {q:Equiv.Perm (WordSites a b)} (Q:q.IsSwap)
    (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (eChild:DaughterSites a b≃WordSites a b)
    (p:RelativeFiber (daughterFlavor j∘eChild.symm) (fun i=>parentLetter L i.val)
      (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b)) q):
    ∃B:ActualBlock ((a+1)+(b+1)), q=Equiv.swap B.startSite B.endSite ∧
      B.a=a ∧ B.b=b ∧ (if j.val<B.start then j.val else j.val+(b+1))=L+1:=by
  obtain ⟨B,W⟩:=every_swap_block q Q
  let e:=B.coords.trans (p.val.trans eChild.symm)
  let t:=eChild.permCongr (daughterRotation a b)
  let r:=B.coords.permCongr (daughterRotation B.a B.b)
  let s:=finRotate ((a+1)+(b+1))
  have K:r=q*s:=by rw [W];exact B.wiring
  have F:p.val⁻¹*t*p.val*s⁻¹=q:=p.property.2
  have C:r=p.val⁻¹*t*p.val:=by
    calc
      r=q*s:=K
      _=(p.val⁻¹*t*p.val*s⁻¹)*s:=congrArg (fun x:Equiv.Perm (WordSites a b)=>x*s) F.symm
      _=_:=by group
  have M:p.val*r=t*p.val:=by rw [C];group
  have A(x:DaughterSites B.a B.b):
      e (daughterRotation B.a B.b x)=daughterRotation a b (e x):=by
    have D:=congrArg (fun q:Equiv.Perm (WordSites a b)=>q (B.coords x)) M
    change p.val (r (B.coords x))=t (p.val (B.coords x)) at D
    have D' : p.val (B.coords (daughterRotation B.a B.b x)) =
        eChild (daughterRotation a b (eChild.symm (p.val (B.coords x)))):=by
      simpa [r,t,Equiv.permCongr_def] using D
    apply eChild.injective
    simpa [e] using D'
  have R:e.permCongr (daughterRotation B.a B.b)=daughterRotation a b:=by
    ext x
    have H:=A (e.symm x)
    simpa [Equiv.permCongr_def] using H
  have flavor(x:DaughterSites B.a B.b):daughterFlavor j (e x)=parentLetter L (B.coords x).val:=
    congrFun p.property.1 (B.coords x)
  have Z:e (Sum.inl 0)=Sum.inl 0:=(anchor_unique j _).mp
    (by rw [flavor,B.anchor_val];simp [parentLetter])
  obtain ⟨S,T⟩:=anchored_sizes e R Z
  let i:Fin (B.a+1):=⟨j.val,by omega⟩
  have E:=transport_power e R j.val (Sum.inl 0)
  change e ((daughterRotation B.a B.b^i.val) (Sum.inl 0))=
    (daughterRotation a b^j.val) (e (Sum.inl 0)) at E
  rw [rotate_left_zero,Z,rotate_left_zero] at E
  have Y:=flavor (Sum.inl i)
  rw [E,B.left_val] at Y
  have D:j≠0:=by intro H;subst j;simpa using J
  have B₂:daughterFlavor j (Sum.inl j:DaughterSites a b)=2:=by simp [daughterFlavor,D]
  rw [B₂] at Y
  have T':(if j.val<B.start then j.val else j.val+(b+1))=L+1:=by
    change (2:Fin 3)=parentLetter L (if j.val<B.start then j.val else j.val+(B.b+1)) at Y
    rw [T] at Y
    unfold parentLetter at Y
    split_ifs at Y <;>simp_all
  exact ⟨B,W,S,T,T'⟩

theorem no_extra_physical_cut {q:Equiv.Perm (WordSites a b)} (Q:q.IsSwap)
    (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (eChild:DaughterSites a b≃WordSites a b)
    (p:RelativeFiber (daughterFlavor j∘eChild.symm) (fun i=>parentLetter L i.val)
      (finRotate ((a+1)+(b+1))) (eChild.permCongr (daughterRotation a b)) q):
    ∃s:ℕ,∃S:s≤a+1,0 < s ∧
      q=Equiv.swap (cutStart (b:=b) S) (cutEnd S) ∧
      (if j.val<s then j.val else j.val+(b+1))=L+1:=by
  obtain ⟨B,W,S,T,H⟩:=corresponding_block Q j J L eChild p
  rcases B with ⟨a',b',s,C,P,N⟩
  dsimp only at S T
  subst a'
  subst b'
  refine ⟨s,C,P,?_,H⟩
  exact W

#print axioms corresponding_block
#print axioms no_extra_physical_cut
end AdS5CFT4.Perturbative.BMNFreeSplit
