import AdS5CFT4.Protected.FourBPSNoTranslation
/-! Actual one-letter energy and SU(4) Cartan shifts of the
selected Q and barQ. The active exterior insertion/erasure
condition is essential. Their charge changes are derived
from the original integer occupations, not assigned weights. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt)
open Finset

def shiftWeight(ch:Bool):Diag→ℂ
 | none=>1/2
 | some a=>if ch then 1/4-(if a=1 then 1 else 0) else (if a=2 then 1 else 0)-1/4

lemma active_removed(p:Occupation)(h:qCoefficient true p≠0):1∈p.2:=by
 by_contra H;apply h;simp [qCoefficient,H]
lemma active_inserted(p:Occupation)(h:qCoefficient false p≠0):2∉p.2:=by
 intro H;apply h;simp [qCoefficient,signInt,H]

lemma shifted_dim(ch:Bool)(s:Fin 2)(p:Occupation):
 dim (qAdvance ch s p).1=dim p.1+1/2:=by
 cases ch <;>fin_cases s <;>
 simp [qAdvance,shiftB,dim,na,nb,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply,
    Fin.sum_univ_two,Nat.cast_add] <;>ring

lemma remove_weight(a:Fin 4)(p:Occupation)(h:1∈p.2):
 rEig a (p.2.erase 1)=rEig a p.2+1/4-(if a=1 then 1 else 0):=by
 have C:((p.2.erase 1).card:ℂ)+1=(p.2.card:ℂ):=by
   exact_mod_cast (card_erase_add_one h)
 unfold rEig
 by_cases H:a=1
 · subst a
   simp only [notMem_erase,if_false,h,if_true]
   linear_combination -C/4
 · have E:a∈p.2.erase 1↔a∈p.2:=by simp [H]
   rw [if_congr E rfl rfl,if_neg H]
   linear_combination -C/4

lemma insert_weight(a:Fin 4)(p:Occupation)(h:2∉p.2):
 rEig a (insert 2 p.2)=rEig a p.2+(if a=2 then 1 else 0)-1/4:=by
 have C:((insert (2:Fin 4) p.2).card:ℂ)=(p.2.card:ℂ)+1:=by
   exact_mod_cast card_insert_of_notMem h
 unfold rEig
 by_cases H:a=2
 · subst a
   simp only [mem_insert_self,if_true,h,if_false]
   linear_combination -C/4
 · have E:a∈insert (2:Fin 4) p.2↔a∈p.2:=by simp [H]
   rw [if_congr E rfl rfl,if_neg H]
   linear_combination -C/4

theorem original_singleton_weight_shift(ch:Bool)(s:Fin 2)(p:Occupation)(d:Diag)(h:qCoefficient ch p≠0):
 diagEig d (qAdvance ch s p)=diagEig d p+shiftWeight ch d:=by
 cases d with
 | none=>exact shifted_dim ch s p
 | some a=>
   cases ch
   · change rEig a (insert 2 p.2)=rEig a p.2+((if a=2 then 1 else 0)-1/4)
     rw [insert_weight a p (active_inserted p h)]
     ring
   · change rEig a (p.2.erase 1)=rEig a p.2+(1/4-(if a=1 then 1 else 0))
     rw [remove_weight a p (active_removed p h)]
     ring

#print axioms original_singleton_weight_shift
end AdS5CFT4.Protected.FourBPS
