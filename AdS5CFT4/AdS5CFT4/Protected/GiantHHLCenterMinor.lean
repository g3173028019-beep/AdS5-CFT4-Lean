import AdS5CFT4.Protected.GiantHHLColorMinor
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Perm.Sign
/-! Exact first diagonal derivative of each principal minor. A fixed
entry in a permutation is removed; the remaining determinant retains
its sign and the original surviving matrix variables. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Finset MvPolynomial Exterior
variable {N:ℕ}
def smallerEquiv {s:Finset (Fin N)}(b:s):(s.erase (b:Fin N)) ≃ {i:s // i≠b} where
 toFun i:=⟨⟨i,(mem_erase.mp i.property).2⟩,fun h=>(mem_erase.mp i.property).1 (congrArg Subtype.val h)⟩
 invFun i:=⟨i.val,mem_erase.mpr ⟨fun h=>i.property (Subtype.ext h),i.val.property⟩⟩
 left_inv i:=rfl
 right_inv i:=rfl
def invPred {s:Finset (Fin N)}(b:s)(p:{q:Equiv.Perm s // q b=b})(i:s):
 p.val i≠b ↔ i≠b:=by
 constructor
 · intro hi e;apply hi;rw [e,p.property]
 · intro hi e;exact hi (p.val.injective (e.trans p.property.symm))
def fixedPerm {s:Finset (Fin N)}(b:s):Equiv.Perm {i:s // i≠b} ≃ {p:Equiv.Perm s // p b=b} where
 toFun q:=⟨Equiv.Perm.ofSubtype q,Equiv.Perm.ofSubtype_apply_of_not_mem q (by simp)⟩
 invFun p:=p.val.subtypePerm (invPred b p)
 left_inv q:=by
  apply Equiv.ext;intro i;apply Subtype.ext
  exact Equiv.Perm.ofSubtype_apply_of_mem q i.property
 right_inv p:=by
  apply Subtype.ext;apply Equiv.Perm.ofSubtype_subtypePerm (invPred b p)
  intro i hi he;apply hi;rw [he,p.property]
def insertFixed {s:Finset (Fin N)}(b:s):Equiv.Perm (s.erase (b:Fin N)) ≃ {p:Equiv.Perm s // p b=b}:=
 (smallerEquiv b).permCongr.trans (fixedPerm b)
lemma fixed_word {s:Finset (Fin N)}(b:s)(q:Equiv.Perm (s.erase (b:Fin N))):
 rowWord (insertFixed b q).val (univ.erase b)=rowWord q univ:=by
 unfold rowWord
 symm
 apply Finset.prod_bij (fun i _=>(smallerEquiv b i).val)
 · intro i _;exact mem_erase.mpr ⟨(smallerEquiv b i).property,mem_univ _⟩
 · intro i _ j _ h;exact (smallerEquiv b).injective (Subtype.ext h)
 · intro j hj
   let a := (smallerEquiv b).symm ⟨j,(mem_erase.mp hj).1⟩
   exact ⟨a,mem_univ _,by dsimp [a];simp⟩
 · intro i _
   congr 1
   apply Prod.ext
   · change (q i:Fin N)=((Equiv.Perm.ofSubtype ((smallerEquiv b).permCongr q)) (smallerEquiv b i).val:Fin N)
     rw [Equiv.Perm.ofSubtype_apply_of_mem (p:=fun j:s=>j≠b) ((smallerEquiv b).permCongr q) (smallerEquiv b i).property]
     simp [Equiv.permCongr,Equiv.equivCongr,smallerEquiv]
   · rfl
lemma fixed_sign {s:Finset (Fin N)}(b:s)(q:Equiv.Perm (s.erase (b:Fin N))):
 weight (insertFixed b q).val=weight q:=by
 unfold insertFixed fixedPerm weight
 simp only [Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.Perm.sign_ofSubtype]
 have h:=Equiv.Perm.sign_eq_sign_of_equiv q ((smallerEquiv b).permCongr q) (smallerEquiv b) (by intro;simp [Equiv.permCongr,Equiv.equivCongr])
 rw [h]
theorem principal_partial {s:Finset (Fin N)}(b:Fin N):
 pderiv (b,b) (minor s)=if b∈s then minor (s.erase b) else 0:=by
 classical
 by_cases hb:b∈s
 · rw [if_pos hb,expand,expand]
   let B:s:=⟨b,hb⟩
   simp only [map_sum,pderiv_mul,dweight,zero_mul,zero_add]
   change (∑p,weight p*pderiv (b,(B:Fin N)) (rowWord p univ))=_
   simp_rw [deriv_word,mem_univ,true_and,show ∀p:Equiv.Perm s,(p B:Fin N)=b ↔ p B=B from fun p=>by change (p B:Fin N)=(B:Fin N) ↔ _;exact Subtype.coe_inj]
   simp only [mul_ite,mul_zero,←Finset.sum_filter]
   rw [←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
   have H:=Equiv.sum_comp (insertFixed B) (fun p:{q:Equiv.Perm s // q B=B}=> weight p.val*rowWord p.val (univ.erase B))
   rw [←H];simp only [fixed_word,fixed_sign];rfl
 · rw [if_neg hb,outside hb]
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.principal_partial
