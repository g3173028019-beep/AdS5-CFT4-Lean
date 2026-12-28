import AdS5CFT4.Moduli.TenS5ChiralE6CubicSlots
import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
abbrev Tri:=Fin 3
abbrev BIdx:=Sum (Tri×Tri) (Axis×Tri)
def lowAxis(a:Tri):Axis:=⟨a.val,by omega⟩
def highAxis(a:Tri):Axis:=⟨a.val+3,by omega⟩
def subAxis(i:Axis):Tri:=⟨i.val%3,by omega⟩
/-- (3,3) mixed gauge slots and six axial multiplicity triples.
Each triple consists of oriented inside gauge, active tensor,
passive tensor, in that order. -/
def oldLabel:BIdx→Idx
 | .inl (a,b)=>.inl (encPair (lowAxis a) (highAxis b))
 | .inr (i,t)=>if t=0 then gaugeOf i else if t=1 then activeT i else passiveT i
def newLabel:Idx→BIdx
 | .inl g=>if mixed g then .inl (subAxis (aOf g),subAxis (bOf g)) else .inr (if bOf g<3 then missLow g else missHigh g,0)
 | .inr p=>.inr (p.1,if (.inr p:Idx)=activeT p.1 then 1 else 2)
lemma cert_SL3_labels:(∀n:BIdx,newLabel (oldLabel n)=n)∧(∀n:Idx,oldLabel (newLabel n)=n):=by decide
def sectorEquiv:BIdx≃Idx:={toFun:=oldLabel,invFun:=newLabel,left_inv:=cert_SL3_labels.1,right_inv:=cert_SL3_labels.2}
/-- I inside gauge is dualized with epsilon_I, J with epsilon_J;
J passive SL2 component has opposite sign. This gives J dual
multiplicity representation instead of an erroneous same sign copy. -/
def basisSign:BIdx→ℤ
 | .inl _=>1
 | .inr (i,t)=>if t=0 then (if i<3 then xSignV i else -xSignV i) else if (t = 2 ∧ (3 : Axis) ≤ i) then -1 else 1
lemma cert_SL3_basisSign:∀n:BIdx,(basisSign n)^2=1:=by decide
def order3Z(a b:Tri):ℤ:=if a=b then 0 else if b<a then -1 else 1
def eps3Z(a b c:Tri):ℤ:=order3Z a b*order3Z a c*order3Z b c
def sameHalf(i j:Axis):Prop:=(i<3↔j<3)
instance(i j:Axis):Decidable (sameHalf i j):=by unfold sameHalf;infer_instance
def sectorPairD(m:Tri×Tri)(u v:Axis×Tri):ℤ:=
 if u.1<3∧3≤v.1 then (if m.1=subAxis u.1∧m.2=subAxis v.1∧u.2=v.2 then 1 else 0)
 else if v.1<3∧3≤u.1 then (if m.1=subAxis v.1∧m.2=subAxis u.1∧u.2=v.2 then 1 else 0) else 0
/-- Exact d-cubic in signed multiplicity basis: det mixed (minus),
the two determinant blocks, and I/J dual bilinear. -/
def sectorD:BIdx→BIdx→BIdx→ℤ
 | .inl a,.inl b,.inl c=> -eps3Z a.1 b.1 c.1*eps3Z a.2 b.2 c.2
 | .inr a,.inr b,.inr c=>if sameHalf a.1 b.1∧sameHalf a.1 c.1 then eps3Z (subAxis a.1) (subAxis b.1) (subAxis c.1)*eps3Z a.2 b.2 c.2 else 0
 | .inl m,.inr u,.inr v=>sectorPairD m u v
 | .inr u,.inl m,.inr v=>sectorPairD m u v
 | .inr u,.inr v,.inl m=>sectorPairD m u v
 | _,_,_=>0
def signedD(n m k:BIdx):ℤ:=basisSign n*basisSign m*basisSign k*dSymbolZ (oldLabel n) (oldLabel m) (oldLabel k)
#print axioms cert_SL3_labels
#print axioms cert_SL3_basisSign
end AdS5CFT4.Moduli.ChiralSL3
