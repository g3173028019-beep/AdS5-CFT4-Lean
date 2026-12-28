import AdS5CFT4.Protected.FourBPSRSeed
/-! Highest-weight calculation modulo actual total translations.
Inactive opposite chirality labels can be moved through active
ones only at the cost of genuine P terms; these must not be
dropped in the raw Fock space. Original Q and barQ preserve
the translation range, so the resulting quotient argument
holds without defining a formal character quotient by fiat. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset

lemma TR_member(i j:Fin 2)(v:WordFock 4):TR i j v∈translations:=by
 have H:LinearMap.range (TR i j)≤translations:=by
   unfold TR translations
   exact le_iSup_of_le i (le_iSup (fun b:Fin 2=>LinearMap.range (wordEven 4 (P i b))) j)
 exact H ⟨v,rfl⟩

lemma preserve_translations(A:WOp 4)(h:∀i j:Fin 2,TR i j*A=A*TR i j)
 (v:WordFock 4)(hv:v∈translations):A v∈translations:=by
 have H:Submodule.map A translations≤translations:=by
   unfold translations
   rw [Submodule.map_iSup]
   apply iSup_le;intro i
   rw [Submodule.map_iSup]
   apply iSup_le;intro j
   rintro w ⟨u,⟨x,rfl⟩,rfl⟩
   have E:=LinearMap.congr_fun (h i j) x
   change TR i j (A x)=A (TR i j x) at E
   change A (TR i j x)∈translations
   rw [←E]
   exact TR_member i j _
 exact H ⟨v,hv,rfl⟩

lemma left_preserve(i:Fin 2)(a:Fin 4)(v:WordFock 4)(h:v∈translations):
 LQ i a v∈translations:=preserve_translations _ (fun r s=>word_TR_left r s i a) _ h
lemma bar_preserve(i:Fin 2)(a:Fin 4)(v:WordFock 4)(h:v∈translations):
 BQ i a v∈translations:=preserve_translations _ (fun r s=>word_TR_bar r s i a) _ h

lemma left_inactive_moved(i j:Fin 2)(a:Fin 4)(h:a∉zOcc.2):
 LQ i a (LQ j 1 fourPrimary)=0:=by
 have E:=LinearMap.congr_fun (actual_LL i j a 1) fourPrimary
 change LQ i a (LQ j 1 fourPrimary)+LQ j 1 (LQ i a fourPrimary)=0 at E
 rwa [left_seed_inactive i a h,map_zero,add_zero] at E

lemma bar_through_left(i j:Fin 2)(a:Fin 4)(v:WordFock 4):
 BQ i a (LQ j 1 v)=(if 1=a then TR j i v else 0)-LQ j 1 (BQ i a v):=by
 have E:=LinearMap.congr_fun (actual_LB j i 1 a) v
 change LQ j 1 (BQ i a v)+BQ i a (LQ j 1 v)=_ at E
 have F:(if 1=a then TR j i else 0) v=(if 1=a then TR j i v else 0):=by split_ifs <;>rfl
 rw [F] at E
 apply eq_sub_iff_add_eq.mpr
 rw [add_comm]
 exact E

lemma inactive_bar_one(i j:Fin 2)(a:Fin 4)(h:a∈zOcc.2):
 BQ i a (LQ j 1 fourPrimary)∈translations:=by
 rw [bar_through_left,bar_seed_inactive i a h,map_zero,sub_zero]
 split_ifs
 · exact TR_member _ _ _
 · exact translations.zero_mem

lemma inactive_bar_two(i:Fin 2)(a:Fin 4)(h:a∈zOcc.2):
 BQ i a (LQ 1 1 (LQ 0 1 fourPrimary))∈translations:=by
 rw [bar_through_left]
 apply translations.sub_mem
 · split_ifs
   · exact TR_member _ _ _
   · exact translations.zero_mem
 · exact left_preserve _ _ _ (inactive_bar_one i 0 a h)

lemma inactive_bar_outer(i j:Fin 2)(a:Fin 4)(h:a∈zOcc.2):
 BQ i a (BQ j 2 (LQ 1 1 (LQ 0 1 fourPrimary)))∈translations:=by
 let v:=LQ 1 1 (LQ 0 1 fourPrimary)
 have E:=LinearMap.congr_fun (actual_BB i j a 2) v
 change BQ i a (BQ j 2 v)+BQ j 2 (BQ i a v)=0 at E
 rw [show BQ i a (BQ j 2 v)= -BQ j 2 (BQ i a v) from eq_neg_of_add_eq_zero_left E]
 exact translations.neg_mem (bar_preserve _ _ _ (inactive_bar_two i a h))

#print axioms preserve_translations
#print axioms inactive_bar_two
#print axioms inactive_bar_outer
end AdS5CFT4.Protected.FourBPS
