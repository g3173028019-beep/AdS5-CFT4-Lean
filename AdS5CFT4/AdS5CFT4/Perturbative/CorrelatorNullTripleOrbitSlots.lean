import AdS5CFT4.Perturbative.CorrelatorNullInsertion
import Mathlib.Logic.Equiv.Fin.Basic

/-! Literal seven-point three-loop f-graph: a doubled unordered pair,
and one unoriented five-cycle on the complementary five points.
The pair/cycle parametrization is independently checked instead of
assuming the orbit multiplicity 7!/20 in arXiv:1108.3557v3 Eq.3.12. -/
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open Equiv

def pairRow : Fin 21→Fin 7→Fin 7 :=
  ![![0,1,2,3,4,5,6],
    ![0,2,1,3,4,5,6],
    ![0,3,1,2,4,5,6],
    ![0,4,1,2,3,5,6],
    ![0,5,1,2,3,4,6],
    ![0,6,1,2,3,4,5],
    ![1,2,0,3,4,5,6],
    ![1,3,0,2,4,5,6],
    ![1,4,0,2,3,5,6],
    ![1,5,0,2,3,4,6],
    ![1,6,0,2,3,4,5],
    ![2,3,0,1,4,5,6],
    ![2,4,0,1,3,5,6],
    ![2,5,0,1,3,4,6],
    ![2,6,0,1,3,4,5],
    ![3,4,0,1,2,5,6],
    ![3,5,0,1,2,4,6],
    ![3,6,0,1,2,4,5],
    ![4,5,0,1,2,3,6],
    ![4,6,0,1,2,3,5],
    ![5,6,0,1,2,3,4]]

def cycleRow : Fin 12→Fin 5→Fin 5 :=
  ![![0,1,2,3,4],
    ![0,1,2,4,3],
    ![0,1,3,2,4],
    ![0,1,3,4,2],
    ![0,1,4,2,3],
    ![0,1,4,3,2],
    ![0,2,1,3,4],
    ![0,2,1,4,3],
    ![0,2,3,1,4],
    ![0,2,4,1,3],
    ![0,3,1,2,4],
    ![0,3,2,1,4]]

theorem pair_bijective:∀a:Fin 21,Function.Bijective (pairRow a):=by decide

theorem pair_sorted:∀a:Fin 21,pairRow a 0<pairRow a 1:=by decide

theorem pair_index_inj:Function.Injective (fun a:Fin 21=>(pairRow a 0,pairRow a 1)):=by decide

def cycleSlot (s:Fin 5)(r:Bool)(i:Fin 5):Fin 5:=if r then s-i else s+i

def cycleWord (p:Fin 12×Fin 5×Bool)(i:Fin 5):Fin 5:=cycleRow p.1 (cycleSlot p.2.1 p.2.2 i)

theorem cycleRow_bijective:∀b:Fin 12,Function.Bijective (cycleRow b):=by decide
theorem cycleSlot_bijective:∀s:Fin 5,∀r:Bool,Function.Bijective (cycleSlot s r):=by decide
theorem cycleWord_bijective(p:Fin 12×Fin 5×Bool):Function.Bijective (cycleWord p):=
  (cycleRow_bijective p.1).comp (cycleSlot_bijective p.2.1 p.2.2)

def cycleKey(f:Fin 5→Fin 5):Finset (Fin 5×Fin 5):=
  Finset.univ.image (fun i=>(min (f i) (f (i+1)),max (f i) (f (i+1))))

theorem cycleKey_index_inj:Function.Injective (fun b:Fin 12=>cycleKey (cycleRow b)):=by decide

theorem cycleKey_invariant(b:Fin 12):∀s:Fin 5,∀r:Bool,cycleKey (cycleWord (b,s,r))=cycleKey (cycleRow b):=by
  fin_cases b <;> decide

theorem cycleSlot_inj:Function.Injective (fun p:Fin 5×Bool=>cycleSlot p.1 p.2):=by decide

/-- Small finite test: the 12 cycles, 5 roots and 2 orientations
give exactly the 120 distinct bijections of the five remaining vertices. -/
theorem cycleWord_inj:Function.Injective cycleWord:=by
  rintro ⟨b,s,r⟩ ⟨b',s',r'⟩ H
  have E:=congrArg cycleKey H
  rw [cycleKey_invariant,cycleKey_invariant] at E
  have B:b=b':=cycleKey_index_inj E
  subst b'
  have W:cycleSlot s r=cycleSlot s' r':=funext (fun i=>(cycleRow_bijective b).injective (congrFun H i))
  have J:(s,r)=(s',r'):=cycleSlot_inj W
  cases J
  rfl

def swapSlot(f:Bool)(i:Fin 2):Fin 2:=if f then 1-i else i

theorem swap_bijective(f:Bool):Function.Bijective (swapSlot f):=by cases f <;> decide

def slot:Fin 2 ⊕ Fin 5 ≃ Fin 7:=finSumFinEquiv

theorem slot_first:slot (.inl 0)=0:=rfl
theorem slot_second:slot (.inl 1)=1:=rfl

abbrev Param:=Fin 21×Fin 12×Bool×Fin 5×Bool

noncomputable def innerPerm(b:Fin 12)(f:Bool)(s:Fin 5)(r:Bool):Equiv.Perm (Fin 2 ⊕ Fin 5):=
  Equiv.sumCongr (Equiv.ofBijective (swapSlot f) (swap_bijective f))
    (Equiv.ofBijective (cycleWord (b,s,r)) (cycleWord_bijective (b,s,r)))

noncomputable def decode(p:Param):Equiv.Perm (Fin 7):=
  slot.symm.trans ((innerPerm p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).trans
    (slot.trans (Equiv.ofBijective (pairRow p.1) (pair_bijective p.1))))

theorem decode_first(p:Param)(i:Fin 2):decode p (slot (.inl i))=
    pairRow p.1 (slot (.inl (swapSlot p.2.2.1 i))):=by
  simp [decode,innerPerm]

theorem decode_cycle(p:Param)(i:Fin 5):decode p (slot (.inr i))=
    pairRow p.1 (slot (.inr (cycleWord (p.2.1,p.2.2.2.1,p.2.2.2.2) i))):=by
  simp [decode,innerPerm]

theorem pair_key (p:Param):
    (min (decode p 0) (decode p 1),max (decode p 0) (decode p 1))=
    (pairRow p.1 0,pairRow p.1 1):=by
  rw [←slot_first,←slot_second,decode_first,decode_first]
  cases H:p.2.2.1
  · simp [swapSlot,H,slot_first,slot_second,min_eq_left (pair_sorted p.1).le,
      max_eq_right (pair_sorted p.1).le]
  · rw [show swapSlot true 0=1 by rfl,
      show swapSlot true 1=0 by rfl]
    simp [slot_first,slot_second,min_eq_right (pair_sorted p.1).le,
      max_eq_left (pair_sorted p.1).le]

theorem decode_inj:Function.Injective decode:=by
  rintro ⟨a,b,f,s,r⟩ ⟨a',b',f',s',r'⟩ H
  have X:=congrArg (fun q:Equiv.Perm (Fin 7)=>(min (q 0) (q 1),max (q 0) (q 1))) H
  rw [pair_key,pair_key] at X
  have E:a=a':=pair_index_inj X
  subst a'
  have K:swapSlot f 0=swapSlot f' 0:=by
    have A:=congrArg (fun q:Equiv.Perm (Fin 7)=>q (slot (.inl 0))) H
    rw [decode_first,decode_first] at A
    exact Sum.inl.inj (slot.injective ((pair_bijective a).injective A))
  have F:f=f':=by cases f <;>cases f' <;>first|rfl|norm_num [swapSlot] at K
  subst f'
  have W:cycleWord (b,s,r)=cycleWord (b',s',r'):=by
    funext i
    have A:=congrArg (fun q:Equiv.Perm (Fin 7)=>q (slot (.inr i))) H
    rw [decode_cycle,decode_cycle] at A
    exact Sum.inr.inj (slot.injective ((pair_bijective a).injective A))
  have J:=cycleWord_inj W
  have B:=congrArg Prod.fst J
  have S:=congrArg (fun p:Fin 12×Fin 5×Bool=>p.2.1) J
  have R:=congrArg (fun p:Fin 12×Fin 5×Bool=>p.2.2) J
  simp only at B S R
  subst b';subst s';subst r';rfl

theorem decode_bijective:Function.Bijective decode:=by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨decode_inj,by norm_num [Param,Fintype.card_perm,Fintype.card_prod]⟩

noncomputable def decodeEquiv:Param≃Equiv.Perm (Fin 7):=Equiv.ofBijective decode decode_bijective

#print axioms decode_bijective
end AdS5CFT4.Perturbative.CorrelatorNullTriple
