import AdS5CFT4.Moduli.LLMBargmannProbeRows
import AdS5CFT4.Localization.SelectedJointPermutation
/-! Mathematical permutation support reused from the independent
real-Hermite calculation, but the actual probe matrices and all
Gaussian integrations are complex Bargmann. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS5CFT4.Localization.SelectedJoint (support_pair)
open AdS5CFT4.Localization.WilsonExchange (swapPartner)
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ)
open MeasureTheory Finset
open scoped BigOperators ComplexConjugate
def hit{N:ℕ}(j:Fin N)(f:ℂ→ℂ)(i:Fin N)(z:ℂ):ℂ:=if i=j then f z else 1
def hit2{N:ℕ}(j k:Fin N)(f g:ℂ→ℂ)(i:Fin N)(z:ℂ):ℂ:=if i=j then f z else if i=k then g z else 1
@[simp] lemma hit_eq{N:ℕ}(j:Fin N)(f:ℂ→ℂ):hit j f j=f:=by funext z;simp [hit]
lemma hit_ne{N:ℕ}{j i:Fin N}(f:ℂ→ℂ)(h:i≠j):hit j f i=(fun _=>1):=by funext z;simp [hit,h]
@[simp] lemma hit2_first{N:ℕ}(j k:Fin N)(f g:ℂ→ℂ):hit2 j k f g j=f:=by funext z;simp [hit2]
lemma hit2_second{N:ℕ}{j k:Fin N}(f g:ℂ→ℂ)(h:k≠j):hit2 j k f g k=g:=by funext z;simp [hit2,h]
lemma hit2_other{N:ℕ}{i j k:Fin N}(f g:ℂ→ℂ)(h:i≠j)(e:i≠k):hit2 j k f g i=(fun _=>1):=by funext z;simp [hit2,h,e]
lemma hit_good{N:ℕ}{u:Fin N→ℕ}{f:ℂ→ℂ}(hf:admissible u f)(j i:Fin N):admissible u (hit j f i):=by
 by_cases h:i=j
 · subst i; simpa using hf
 · rw [hit_ne f h];exact const_admissible u 1
lemma hit2_good{N:ℕ}{u:Fin N→ℕ}{f g:ℂ→ℂ}(hf:admissible u f)(hg:admissible u g)(j k i:Fin N):
 admissible u (hit2 j k f g i):=by
 by_cases h:i=j
 · subst i;simpa using hf
 · by_cases e:i=k
   · subst i;rw [hit2_second f g h];exact hg
   · rw [hit2_other f g h e];exact const_admissible u 1
lemma hit_product{n:ℕ}(j:Fin (n+1))(f:ℂ→ℂ)(x:Fin (n+1)→ℂ):
 (∏i,hit j f i (x i))=f (x j):=by
 rw [Fin.prod_univ_succAbove _ j]
 simp [hit,Fin.succAbove_ne]
lemma hit2_product{n:ℕ}(j:Fin (n+2))(l:Fin (n+1))(f g:ℂ→ℂ)(x:Fin (n+2)→ℂ):
 (∏i,hit2 j (j.succAbove l) f g i (x i))=f (x j)*g (x (j.succAbove l)):=by
 rw [Fin.prod_univ_succAbove _ j,Fin.prod_univ_succAbove _ l]
 have N(i:Fin n):j.succAbove (l.succAbove i)≠j.succAbove l:=
   fun e=>Fin.succAbove_ne l i (Fin.succAbove_right_inj.mp e)
 simp [hit2,Fin.succAbove_ne,N]
lemma gram_one{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(a b:Fin N):
 gram u (fun _=>1) a b=if a=b then 1 else 0:=by
 simpa [gram] using pair_unit hu a b
lemma hit_gram{n:ℕ}{u:Fin (n+1)→ℕ}(hu:Function.Injective u)(j:Fin (n+1))(f:ℂ→ℂ)(p q:Perm (n+1)):
 (∏i,gram u (hit j f i) (p i) (q i))=
 gram u f (p j) (q j)*∏i:Fin n,(if p (j.succAbove i)=q (j.succAbove i) then 1 else 0):=by
 rw [Fin.prod_univ_succAbove _ j]
 simp [hit_ne,Fin.succAbove_ne,gram_one hu]
lemma hit2_gram{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u)(j:Fin (n+2))(l:Fin (n+1))
 (f g:ℂ→ℂ)(p q:Perm (n+2)):
 (∏i,gram u (hit2 j (j.succAbove l) f g i) (p i) (q i))=
 gram u f (p j) (q j)*gram u g (p (j.succAbove l)) (q (j.succAbove l))*
 ∏i:Fin n,(if p (j.succAbove (l.succAbove i))=q (j.succAbove (l.succAbove i)) then 1 else 0):=by
 rw [Fin.prod_univ_succAbove _ j,Fin.prod_univ_succAbove _ l]
 have N(i:Fin n):j.succAbove (l.succAbove i)≠j.succAbove l:=
   fun e=>Fin.succAbove_ne l i (Fin.succAbove_right_inj.mp e)
 simp [hit2_second,hit2_other,Fin.succAbove_ne,N,gram_one hu]
 ring
lemma equal_outside_one{N:ℕ}(j:Fin N)(p q:Perm N)(H:∀i,i≠j→p i=q i):p=q:=by
 apply Equiv.ext
 intro i
 by_cases h:i=j
 · subst i
   by_contra ne
   let t:=q.symm (p j)
   have ht:t≠j:=by
    intro e
    apply ne
    have E:q t=p j:=q.apply_symm_apply _
    rw [e] at E
    exact E.symm
   have E:=H t ht
   have E2:q t=p j:=q.apply_symm_apply _
   exact ht (p.injective (E.trans E2))
 · exact H i h
lemma single_row_vanish{n:ℕ}(j:Fin (n+1))(p q:Perm (n+1))(ne:q≠p):
 (∏i:Fin n,(if p (j.succAbove i)=q (j.succAbove i) then (1:ℂ) else 0))=0:=by
 have E:∃i,i≠j∧p i≠q i:=by by_contra! h;exact ne (equal_outside_one j p q h).symm
 obtain ⟨i,ni,neq⟩:=E
 obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq ni
 apply prod_eq_zero (mem_univ r)
 rw [hr,if_neg neq]
theorem one_rows{n:ℕ}(j:Fin (n+1))(A:Fin (n+1)→Fin (n+1)→ℂ)(p:Perm (n+1)):
 (∑q:Perm (n+1),epsilon p*epsilon q*A (p j) (q j)*
   ∏i:Fin n,(if p (j.succAbove i)=q (j.succAbove i) then 1 else 0))=A (p j) (p j):=by
 rw [←sum_subset (s₁:={p}) (s₂:=univ) (subset_univ _) (by
  intro q _ h;have ne:q≠p:=by simpa using h
  rw [single_row_vanish j p q ne,mul_zero])]
 simp [eps_square]
def doubleRow(n:ℕ)(G:Fin (n+2)→Fin (n+2)→Fin (n+2)→Fin (n+2)→ℂ)
 (j:Fin (n+2))(l:Fin (n+1))(p q:Perm (n+2)):ℂ:=
 epsilon p*epsilon q*G (p j) (q j) (p (j.succAbove l)) (q (j.succAbove l))*
 ∏i:Fin n,(if p (j.succAbove (l.succAbove i))=q (j.succAbove (l.succAbove i)) then 1 else 0)
lemma double_row_vanish(n:ℕ)(G:Fin (n+2)→Fin (n+2)→Fin (n+2)→Fin (n+2)→ℂ)
 (j:Fin (n+2))(l:Fin (n+1))(p q:Perm (n+2))
 (P:q≠p)(Q:q≠swapPartner p j (j.succAbove l)):doubleRow n G j l p q=0:=by
 have A:∃i:Fin (n+2),i≠j∧i≠j.succAbove l∧q i≠p i:=by
  by_contra! H
  exact (support_pair (Fin.ne_succAbove _ _) p q H).elim P Q
 obtain ⟨i,J,K,H⟩:=A
 obtain ⟨r,E⟩:=AdS5CFT4.Localization.JointHermite.rest_cover (rfl:j.succAbove l=j.succAbove l) J K
 unfold doubleRow
 rw [prod_eq_zero (mem_univ r) (by rw [E,if_neg (Ne.symm H)]),mul_zero]
theorem double_rows(n:ℕ)(G:Fin (n+2)→Fin (n+2)→Fin (n+2)→Fin (n+2)→ℂ)
 (j:Fin (n+2))(l:Fin (n+1))(p:Perm (n+2)):
 ∑q:Perm (n+2),doubleRow n G j l p q=
 G (p j) (p j) (p (j.succAbove l)) (p (j.succAbove l))-
 G (p j) (p (j.succAbove l)) (p (j.succAbove l)) (p j):=by
 let k:=j.succAbove l
 have jk:j≠k:=Fin.ne_succAbove j l
 have N:p≠swapPartner p j k:=by
  intro H
  have E:=congrArg (fun q:Perm (n+2)=>q j) H
  exact jk (p.injective (by simpa [swapPartner] using E))
 rw [←sum_subset (s₁:=({p,swapPartner p j k}:Finset _)) (s₂:=univ) (subset_univ _) (by
  intro q _ Q
  simp only [mem_insert,mem_singleton,not_or] at Q
  exact double_row_vanish n G j l p q Q.1 Q.2),sum_pair N]
 have E:epsilon (swapPartner p j k)= -epsilon p:=by simp [epsilon,swapPartner,Equiv.Perm.sign_swap jk]
 have R(i:Fin n):(swapPartner p j k) (j.succAbove (l.succAbove i))=p (j.succAbove (l.succAbove i)):=by
  unfold swapPartner
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) (by
    intro H
    have eq:l.succAbove i=l:=(Fin.succAbove_right_inj).mp H
    exact Fin.succAbove_ne l i eq)]
 unfold doubleRow
 change epsilon p*epsilon p*G (p j) (p j) (p k) (p k)*_+
   epsilon p*epsilon (swapPartner p j k)*G (p j) ((swapPartner p j k) j)
   (p k) ((swapPartner p j k) k)*_ = _
 simp only [eps_square,E,mul_neg,R,one_mul,↓reduceIte,prod_const_one]
 simp [swapPartner,jk,sub_eq_add_neg]
 rfl
#print axioms hit2_gram
#print axioms one_rows
#print axioms double_rows
end AdS5CFT4.Moduli.LLM.Probe
