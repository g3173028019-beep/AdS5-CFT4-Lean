import AdS5CFT4.SUSY.SingletonScalarCartan
import AdS5CFT4.SUSY.SingletonScalarOverlap

/-! A nonzero scalar overlap can be isolated by a finite product
of the *actual* diagonal generators D and traceless SU(4)
Cartans. Every other occupied legal basis coefficient has a
separating eigenvalue. The outer bonus B is not used. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

def prune(d:Diag)(s t:Occupation)(v:Fock):Fock:=
 (diagEig d s-diagEig d t)⁻¹ • (diagOp d v-(diagEig d t) • v)

theorem prune_coord(d:Diag)(s t u:Occupation)(v:Fock):
 coordinate u (prune d s t v)=
 ((diagEig d s-diagEig d t)⁻¹*(diagEig d u-diagEig d t))*coordinate u v:=by
 unfold prune
 have H:=LinearMap.congr_fun (diag_coord d u) v
 change coordinate u (diagOp d v)=diagEig d u • coordinate u v at H
 rw [map_smul,map_sub,map_smul,H]
 simp only [smul_eq_mul]
 ring

lemma prune_keep(d:Diag)(s t:Occupation)(v:Fock)(h:diagEig d s≠diagEig d t):
 coordinate s (prune d s t v)=coordinate s v:=by
 rw [prune_coord,inv_mul_cancel₀ (sub_ne_zero.mpr h),one_mul]

lemma prune_kill(d:Diag)(s t:Occupation)(v:Fock):
 coordinate t (prune d s t v)=0:=by
 rw [prune_coord,sub_self,mul_zero,zero_mul]

section FiniteExtract
variable (M:Submodule ℂ Fock)
variable (stable:∀d:Diag,∀v∈M,diagOp d v∈M)
include stable

lemma prune_preserves(d:Diag)(s t:Occupation)(v:Fock)(hv:v∈M):
 prune d s t v∈M:=
 M.smul_mem _ (M.sub_mem (stable d v hv) (M.smul_mem _ hv))

theorem finite_extract(s:Finset (Fin 4))(hs:s.card=2):
 ∀T:Finset Occupation,(0,s)∉T→(∀t∈T,legal t.1 t.2)→
 ∀v:Fock,v∈M→(∀i,i∉Insert.insert (0,s) T→coordinate i v=0)→
 ∃w∈M, coordinate (0,s) w=coordinate (0,s) v∧
    ∀i,i≠(0,s)→coordinate i w=0:=by
 intro T
 induction T using Finset.induction_on with
 | empty=>
   intro hn hlegal v hv hzero
   refine ⟨v,hv,rfl,?_⟩
   intro i hi
   exact hzero i (by simpa)
 | @insert t T ht ih=>
   intro hn hlegal v hv hzero
   have hst:(0,s)≠t:=by intro H;apply hn;rw [H];exact mem_insert_self _ _
   have htleg:=hlegal t (mem_insert_self _ _)
   obtain ⟨d,sep⟩:=scalar_separation s hs t htleg hst
   let w:=prune d (0,s) t v
   have hw:w∈M:=prune_preserves M stable _ _ _ _ hv
   have Wzero:∀i,i∉Insert.insert (0,s) T→coordinate i w=0:=by
    intro i hi
    by_cases H:i=t
    · subst i
      exact prune_kill _ _ _ _
    · have hz:i∉Insert.insert (0,s) (Insert.insert t T):=by
       simp only [mem_insert,not_or] at hi ⊢
       exact ⟨hi.1,H,hi.2⟩
      unfold w;rw [prune_coord,hzero i hz,mul_zero]
   obtain ⟨w',hw',val,supp⟩:=ih (fun h=>hn (mem_insert_of_mem h))
     (fun t' ht'=>hlegal t' (mem_insert_of_mem ht')) w hw Wzero
   refine ⟨w',hw',val.trans ?_,supp⟩
   exact prune_keep _ _ _ _ sep

lemma gram_coordinate(t:Occupation)(v:Fock):
 gram (basis t) v=(gramWeight t:ℂ)*coordinate t v:=by
 unfold gram
 rw [Module.Basis.repr_self,Finsupp.support_single t (one_ne_zero: (1:ℂ)≠0),sum_singleton]
 change (gramWeight t:ℂ)*star ((Finsupp.single t (1:ℂ)) t)*basis.repr v t=_
 rw [Finsupp.single_eq_same,star_one,mul_one]
 rfl

theorem scalar_extract(s:Finset (Fin 4))(hs:s.card=2)(v:Fock)
 (hv:v∈M)(hp:physical v)(hgram:gram (basis (0,s)) v≠0):
 basis (0,s)∈M:=by
 let T:Finset Occupation:=(basis.repr v).support.erase (0,s)
 have hlegal(t:Occupation)(ht:t∈T):legal t.1 t.2:=by
  by_contra H
  exact Finsupp.mem_support_iff.mp (mem_of_mem_erase ht)
    ((actual_legal_support v).mp hp t H)
 have hz(i:Occupation)(hi:i∉Insert.insert (0,s) T):coordinate i v=0:=by
  change basis.repr v i=0
  apply Finsupp.notMem_support_iff.mp
  intro H
  apply hi
  by_cases e:i=(0,s)
  · rw [e];exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_erase.mpr ⟨e,H⟩)
 obtain ⟨w,hw,val,supp⟩:=finite_extract M stable s hs T (notMem_erase _ _) hlegal v hv hz
 have c0:coordinate (0,s) v≠0:=by
  rw [gram_coordinate M stable] at hgram
  exact fun h=>hgram (by rw [h,mul_zero])
 have E:w=coordinate (0,s) v • basis (0,s):=by
  apply basis.repr.injective
  ext t
  change coordinate t w=basis.repr (coordinate (0,s) v • basis (0,s)) t
  rw [map_smul]
  change coordinate t w=coordinate (0,s) v*basis.repr (basis (0,s)) t
  rw [basis.repr_self_apply (0,s) t]
  by_cases ht:t=(0,s)
  · subst t;simp [val]
  · rw [supp t ht,if_neg (Ne.symm ht),mul_zero]
 rw [E] at hw
 exact (M.smul_mem_iff c0).mp hw

end FiniteExtract

#print axioms prune_coord
#print axioms finite_extract
#print axioms scalar_extract
end AdS5CFT4.SUSY.Singleton
