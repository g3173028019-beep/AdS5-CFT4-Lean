import AdS5CFT4.Protected.FourBPSSelectedDescendant
/-! The selected four-fermion coefficient is zero on every
translated word, not just on selected candidate ancestors.
A single local P creates both dotted and undotted bosons on
one site, whereas this target has one chirality per site.
Consequently the four-Q descendant has a genuinely nonzero
class modulo all total P descendants. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open scoped TensorProduct

def translate(a b:Fin 2)(p:Occupation):Occupation:=(p.1+bStep b+aStep a,p.2)

theorem actual_translation_site{n:ℕ}(j:Fin n)(a b:Fin 2)(p:WordOcc n):
 site j (P a b) (wordBasis n p)=wordBasis n (Function.update p j (translate a b (p j))):=by
 rw [wordBasis_read,wordBasis_read]
 unfold site
 rw [PiTensorProduct.map_tprod]
 congr 1
 funext k
 by_cases h:k=j
 · subst k
   rw [siteFamily_here,Function.update_self]
   exact P_basis a b _ _
 · simp [siteFamily_else k j _ h,Function.update_of_ne h]

lemma both_added(a b:Fin 2)(p:Occupation):
 (translate a b p).1 (.inl a)>0∧(translate a b p).1 (.inr b)>0:=by
 simp [translate,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply]

lemma target_one_chirality(j:Fin 4)(a b:Fin 2):
 (p4 j).1 (.inl a)=0∨(p4 j).1 (.inr b)=0:=by
 rw [p4_read]
 fin_cases j <;>simp [left_read,right_read,aStep,bStep,Finsupp.single_apply]

lemma translated_ne_target(j:Fin 4)(a b:Fin 2)(p:WordOcc 4):
 Function.update p j (translate a b (p j))≠p4:=by
 intro E
 have H:=congrFun E j
 rw [Function.update_self] at H
 have T:=both_added a b (p j)
 rw [H] at T
 rcases target_one_chirality j a b with h|h <;>omega

theorem annihilate_all_translation(a b:Fin 2)(v:WordFock 4):
 wordCoord p4 (wordEven 4 (P a b) v)=0:=by
 have H:(wordCoord p4).comp (wordEven 4 (P a b))=0:=by
   apply (wordBasis 4).ext
   intro p
   simp only [LinearMap.comp_apply,wordEven,LinearMap.sum_apply,map_sum,
     actual_translation_site,wordCoord_basis,LinearMap.zero_apply]
   exact sum_eq_zero fun j _=>if_neg (translated_ne_target j a b p)
 exact LinearMap.congr_fun H v

def translations:Submodule ℂ (WordFock 4):=⨆a:Fin 2,⨆b:Fin 2,LinearMap.range (wordEven 4 (P a b))
theorem all_translation_range_in_kernel:translations≤LinearMap.ker (wordCoord p4):=by
 unfold translations
 apply iSup_le;intro a
 apply iSup_le;intro b
 rintro v ⟨w,rfl⟩
 exact annihilate_all_translation a b w

theorem actual_nonzero_primary_quotient: d4 ∉ translations:=by
 intro h
 have E:=all_translation_range_in_kernel h
 change wordCoord p4 d4=0 at E
 rw [actual_fourQ_nonzero_component] at E
 norm_num at E

#print axioms actual_translation_site
#print axioms annihilate_all_translation
#print axioms actual_nonzero_primary_quotient
end AdS5CFT4.Protected.FourBPS
