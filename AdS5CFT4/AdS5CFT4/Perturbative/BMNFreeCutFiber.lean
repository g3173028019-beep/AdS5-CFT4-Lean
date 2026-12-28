import AdS5CFT4.Perturbative.BMNFreeLeadingGram
import AdS5CFT4.Perturbative.BMNFreeCyclicFiber

/-! Compare two literal Wick bijections with the same
relative transposition cut. Their difference is exactly a
flavor-preserving child centralizer. Canonical cyclic
coordinates on the child turn that centralizer into the
actual one-anchor/vacuum alignment fiber. Thus, given an
explicit compatible relabeling of a cut, every such fiber
has precisely the vacuum length as its multiplicity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm
open AdS5CFT4.Protected.ColorLoops
open scoped Classical

variable {n:ℕ}{κ:Type*}[Fintype κ]
def FixedCutFiber(f g:Fin n→κ)(s t:Equiv.Perm (Fin n))(a b:Fin n):Type:=
  {p:Equiv.Perm (Fin n)//f∘p=g ∧ loopPerm s t p=Equiv.swap a b}
def FlavorCentral(f:Fin n→κ)(t:Equiv.Perm (Fin n)):Type:=
  {p:Equiv.Perm (Fin n)//Commute p t ∧ f∘p=f}

noncomputable instance cutFintype(f g:Fin n→κ)(s t:Equiv.Perm (Fin n))(a b:Fin n):
    Fintype (FixedCutFiber f g s t a b):=by unfold FixedCutFiber;infer_instance
noncomputable instance centralFintype(f:Fin n→κ)(t:Equiv.Perm (Fin n)):
    Fintype (FlavorCentral f t):=by unfold FlavorCentral;infer_instance

def cutFiberEquiv {f g:Fin n→κ}{s t:Equiv.Perm (Fin n)}{a b:Fin n}
    (p0:FixedCutFiber f g s t a b):FixedCutFiber f g s t a b≃FlavorCentral f t where
  toFun p:=⟨p.val*p0.val⁻¹,by
    have E:p.val⁻¹*t*p.val=p0.val⁻¹*t*p0.val:=by
      have H:=p.property.2.trans p0.property.2.symm
      have K:=congrArg (fun q:Equiv.Perm (Fin n)=>q*s) H
      simpa [loopPerm,mul_assoc] using K
    constructor
    · change (p.val*p0.val⁻¹)*t=t*(p.val*p0.val⁻¹)
      calc
        _=p.val*(p0.val⁻¹*t*p0.val)*p0.val⁻¹:=by group
        _=p.val*(p.val⁻¹*t*p.val)*p0.val⁻¹:=by rw [E]
        _=_:=by group
    · funext i
      change f (p.val (p0.val.symm i))=f i
      rw [show f (p.val (p0.val.symm i))=g (p0.val.symm i) from congrFun p.property.1 _]
      have H:=congrFun p0.property.1 (p0.val.symm i)
      simpa using H.symm⟩
  invFun r:=⟨r.val*p0.val,by
    constructor
    · funext i
      change f (r.val (p0.val i))=g i
      rw [show f (r.val (p0.val i))=f (p0.val i) from congrFun r.property.2 _]
      exact congrFun p0.property.1 i
    · unfold loopPerm
      calc
        _=p0.val⁻¹*(r.val⁻¹*(t*r.val))*p0.val*s⁻¹:=by group
        _=p0.val⁻¹*(r.val⁻¹*(r.val*t))*p0.val*s⁻¹:=by rw [r.property.1.eq]
        _=p0.val⁻¹*t*p0.val*s⁻¹:=by group
        _=Equiv.swap a b:=p0.property.2⟩
  left_inv p:=Subtype.ext (by group)
  right_inv r:=Subtype.ext (by group)

def canonicalFlavorCentral {a b:ℕ}(j:Fin (a+1))(e:DaughterSites a b≃Fin n):
    Alignment (b:=b) j≃FlavorCentral (daughterFlavor j∘e.symm) (e.permCongr (daughterRotation a b)):=
  e.permCongr.subtypeEquiv (fun p=>by
    change (Commute p (daughterRotation a b) ∧ daughterFlavor j∘p=daughterFlavor j) ↔
      (Commute (e.permCongr p) (e.permCongr (daughterRotation a b)) ∧
        (daughterFlavor j∘e.symm)∘(e.permCongr p)=daughterFlavor j∘e.symm)
    constructor
    · rintro ⟨C,F⟩
      constructor
      · change e.permCongr p*e.permCongr (daughterRotation a b)=_
        rw [←Equiv.permCongr_mul,←Equiv.permCongr_mul,C.eq]
      · funext i
        change daughterFlavor j (e.symm ((e.permCongr p) i))=daughterFlavor j (e.symm i)
        have E:e.symm ((e.permCongr p) i)=p (e.symm i):=by simp [Equiv.permCongr_def]
        rw [E];exact congrFun F _
    · rintro ⟨C,F⟩
      constructor
      · apply e.permCongr.injective
        rw [Equiv.permCongr_mul,Equiv.permCongr_mul]
        exact C.eq
      · funext i
        have E:=congrFun F (e i)
        simpa [Equiv.permCongr_def,Function.comp_def] using E)

theorem actual_cut_fiber_multiplicity {a b:ℕ}(j:Fin (a+1))(e:DaughterSites a b≃Fin n)
    (g:Fin n→Fin 3)(s:Equiv.Perm (Fin n))(u v:Fin n)
    (p0:FixedCutFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) u v):
    Fintype.card (FixedCutFiber (daughterFlavor j∘e.symm) g s
      (e.permCongr (daughterRotation a b)) u v)=b+1:=by
  rw [Fintype.card_congr ((cutFiberEquiv p0).trans (canonicalFlavorCentral j e).symm),alignment_count]

#print axioms cutFiberEquiv
#print axioms actual_cut_fiber_multiplicity
end AdS5CFT4.Perturbative.BMNFreeSplit
