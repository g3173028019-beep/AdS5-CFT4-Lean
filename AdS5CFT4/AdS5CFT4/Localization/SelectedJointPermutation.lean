import AdS5CFT4.Localization.JointHermiteRows
import Mathlib.GroupTheory.Perm.Support.Finset.Card
/-! Occupation-independent two-marked contraction identity. Only
color permutation signs and the genuine complement of distinct
marks occur. The four-index Gram factor is arbitrary, allowing all
finite selected Hermite orbitals without repeating any integral
or fitting consecutive-rank formulae. -/
open Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open JointHermite WilsonExchange
lemma support_pair{N:ℕ}{j k:Fin N}(J:j≠k)(p q:Equiv.Perm (Fin N))
    (H:∀i,i≠j→i≠k→q i=p i):q=p ∨ q=swapPartner p j k:=by
  let r:=p⁻¹*q
  have R:∀ i:Fin N,r i=p.symm (q i):=by intro i;rfl
  have S:r.supportFinset⊆{j,k}:=by
    intro a A
    by_contra B
    simp only [mem_insert,mem_singleton,not_or] at B
    have E:=H a B.1 B.2
    apply Equiv.Perm.mem_supportFinset_iff.mp A
    rw [R,E,p.symm_apply_apply]
  by_cases E:r=1
  · left
    have F:q=p*r:=by unfold r;rw [←mul_assoc,mul_inv_cancel,one_mul]
    rw [F,E,mul_one]
  · right
    have C:r.supportFinset.card=2:=by
      have A:=Equiv.Perm.two_le_card_supportFinset_of_ne_one E
      have B:=Finset.card_le_card S
      rw [Finset.card_pair J] at B
      omega
    obtain ⟨a,b,A,F⟩:=Equiv.Perm.card_supportFinset_eq_two.mp C
    have M:r.supportFinset={j,k}:=Finset.eq_of_subset_of_card_le S (by rw [C,Finset.card_pair J])
    have B:({a,b}:Finset (Fin N))={j,k}:=by rw [←M,F,Equiv.Perm.supportFinset_swap A]
    have P:a=j ∨ a=k:=by
      have h:a∈({j,k}:Finset (Fin N)):=by rw [←B];simp
      simpa using h
    have Q:b=j ∨ b=k:=by
      have h:b∈({j,k}:Finset (Fin N)):=by rw [←B];simp
      simpa using h
    have I:r=Equiv.swap j k:=by
      rcases P with rfl|rfl <;> rcases Q with rfl|rfl
      · exact (A rfl).elim
      · exact F
      · simpa [Equiv.swap_comm] using F
      · exact (A rfl).elim
    have G:q=p*r:=by unfold r;rw [←mul_assoc,mul_inv_cancel,one_mul]
    rw [G,I,swapPartner]
def permRow(n:ℕ)(G:Fin (n+2)→Fin (n+2)→Fin (n+2)→Fin (n+2)→ℝ)
    (j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2))):ℝ:=
  eps p*eps q*G (p j) (q j) (p (j.succAbove l)) (q (j.succAbove l))*
    ∏i:Fin n,(if p (j.succAbove (l.succAbove i))=q (j.succAbove (l.succAbove i)) then 1 else 0)
lemma row_vanish(n:ℕ)(G:Fin (n+2)→Fin (n+2)→Fin (n+2)→Fin (n+2)→ℝ)
    (j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2)))
    (P:q≠p)(Q:q≠swapPartner p j (j.succAbove l)):permRow n G j l p q=0:=by
  have A:∃i:Fin (n+2),i≠j∧i≠j.succAbove l∧q i≠p i:=by
    by_contra! H
    exact (support_pair (Fin.ne_succAbove _ _) p q H).elim P Q
  obtain ⟨i,J,K,H⟩:=A
  obtain ⟨r,E⟩:=rest_cover (rfl:j.succAbove l=j.succAbove l) J K
  unfold permRow
  rw [prod_eq_zero (mem_univ r) (by rw [E,if_neg (Ne.symm H)]),mul_zero]
theorem sum_rows(n:ℕ)(G:Fin (n+2)→Fin (n+2)→Fin (n+2)→Fin (n+2)→ℝ)
    (j:Fin (n+2))(l:Fin (n+1))(p:Equiv.Perm (Fin (n+2))):
    ∑q:Equiv.Perm (Fin (n+2)),permRow n G j l p q=
      G (p j) (p j) (p (j.succAbove l)) (p (j.succAbove l))-
      G (p j) (p (j.succAbove l)) (p (j.succAbove l)) (p j):=by
  let k:=j.succAbove l
  have jk:j≠k:=Fin.ne_succAbove j l
  have N:p≠swapPartner p j k:=by
    intro H
    have E:=congrArg (fun q:Equiv.Perm (Fin (n+2))↦q j) H
    exact jk (p.injective (by simpa [swapPartner] using E))
  rw [←sum_subset (s₁:=({p,swapPartner p j k}:Finset _)) (s₂:=univ) (subset_univ _) (by
      intro q _ Q
      simp only [mem_insert,mem_singleton,not_or] at Q
      exact row_vanish n G j l p q Q.1 Q.2),sum_pair N]
  have S:eps p*eps p=1:=by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit
  have E:eps (swapPartner p j k)= -eps p:=by simp [eps,swapPartner,Equiv.Perm.sign_swap jk]
  have R(i:Fin n):(swapPartner p j k) (j.succAbove (l.succAbove i))=p (j.succAbove (l.succAbove i)):=by
    unfold swapPartner
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) (by
      intro H
      have eq:l.succAbove i=l:=(Fin.succAbove_right_inj).mp H
      exact Fin.succAbove_ne l i eq)]
  unfold permRow
  change eps p*eps p*G (p j) (p j) (p k) (p k)*_+
      eps p*eps (swapPartner p j k)*G (p j) ((swapPartner p j k) j)
      (p k) ((swapPartner p j k) k)*_ = _
  simp only [S,E,mul_neg,R,one_mul,↓reduceIte,prod_const_one]
  simp [swapPartner,jk,sub_eq_add_neg]
  rfl
#print axioms sum_rows
end AdS5CFT4.Localization.SelectedJoint
