import AdS5CFT4.Perturbative.FermionBridgeBlock
import Mathlib.Tactic.LinearCombination

/-! Recover the original two independent ordered occupation sums
for three nonprotected SU(1|1) legs, using the genuine finite
sorting equivalence in each separate bridge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Function Equiv Equiv.Perm

theorem sum_by_occupation{n l:ℕ}(W:(Fin n→Fin l)→ℂ)
    (Z:∀ f,¬Injective f→W f=0)
    (P:∀ f (σ:Perm (Fin n)),W (f∘σ)=W f):
    (∑ f:Fin n→Fin l,W f)=(n.factorial:ℂ)*∑ s:SiteSet n l,W (sorted s):=by
  classical
  calc
    _=∑ f:Occupation n l,W f.val:=by
      have S:(∑ f:Occupation n l,W f.val)=∑ f∈univ.filter (fun f:Fin n→Fin l=>Injective f),W f:=by
        rw [←sum_subtype_eq_sum_filter,subtype_univ]
      rw [S]
      symm
      apply sum_subset (filter_subset _ _)
      intro f hf nf
      exact Z f (by simpa using nf)
    _=∑ t:SiteSet n l × Perm (Fin n),W ((tagged t).val):=by
      symm
      exact Fintype.sum_equiv (occupancyEquiv n l) _ _ (fun _=>rfl)
    _=∑ s:SiteSet n l,∑ _σ:Perm (Fin n),W (sorted s):=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl;intro s _
      apply sum_congr rfl;intro σ _
      exact P (sorted s) σ
    _=_:=by
      simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rw [←mul_sum]

variable {n m l h:ℕ}

abbrev Legs:=Fin n⊕Fin m

def gradedProduct(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ)
    (f:Fin n→Fin l)(g:Fin m→Fin h):ℂ:=
  det (bothRead A E f g)*det (readB D f)*det (readB F g)

theorem graded_left_zero(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ)
    (f:Fin n→Fin l)(g:Fin m→Fin h)(N:¬Injective f):
    gradedProduct A E D F f g=0:=by
  obtain ⟨i,j,H,V⟩:∃ i j,f i=f j ∧ i≠j:=by
    unfold Injective at N
    push_neg at N
    exact N
  have K:det (readB D f)=0:=by
    apply det_zero_of_row_eq V
    funext k
    simp [readB,H]
  unfold gradedProduct
  rw [K,mul_zero,zero_mul]

theorem graded_right_zero(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ)
    (f:Fin n→Fin l)(g:Fin m→Fin h)(N:¬Injective g):
    gradedProduct A E D F f g=0:=by
  obtain ⟨i,j,H,V⟩:∃ i j,g i=g j ∧ i≠j:=by
    unfold Injective at N
    push_neg at N
    exact N
  have K:det (readB F g)=0:=by
    apply det_zero_of_row_eq V
    funext k
    simp [readB,H]
  unfold gradedProduct
  rw [K,mul_zero]

theorem graded_left_invariant(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ)
    (f:Fin n→Fin l)(g:Fin m→Fin h)(σ:Perm (Fin n)):
    gradedProduct A E D F (f∘σ) g=gradedProduct A E D F f g:=by
  unfold gradedProduct
  rw [show det (bothRead A E (f∘σ) g)=signedCoeff σ*signedCoeff (1:Perm (Fin m))*det (bothRead A E f g) from both_permuted A E f g σ 1,readB_permuted]
  simp only [signedCoeff,sign_one,Units.val_one,Int.cast_one,mul_one,one_mul,Function.comp_def,
    Equiv.Perm.one_apply]
  -- normalize both occurrences of the actual sign
  have H:=perm_sign_squared σ
  unfold signedCoeff at H
  linear_combination (det (bothRead A E f g)*det (readB D f)*det (readB F g))*H

theorem graded_right_invariant(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ)
    (f:Fin n→Fin l)(g:Fin m→Fin h)(τ:Perm (Fin m)):
    gradedProduct A E D F f (g∘τ)=gradedProduct A E D F f g:=by
  unfold gradedProduct
  rw [show det (bothRead A E f (g∘τ))=signedCoeff (1:Perm (Fin n))*signedCoeff τ*det (bothRead A E f g) from both_permuted A E f g 1 τ,readB_permuted]
  simp only [signedCoeff,sign_one,Units.val_one,Int.cast_one,mul_one,one_mul,Function.comp_def,
    Equiv.Perm.one_apply]
  have H:=perm_sign_squared τ
  unfold signedCoeff at H
  linear_combination (det (bothRead A E f g)*det (readB D f)*det (readB F g))*H

def bothOrdered(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ):ℂ:=
  ∑ s:SiteSet n l,∑ t:SiteSet m h,gradedProduct A E D F (sorted s) (sorted t)

theorem both_ordered_det(A:Matrix (Legs (n:=n) (m:=m)) (Fin l) ℂ)
    (E:Matrix (Legs (n:=n) (m:=m)) (Fin h) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(F:Matrix (Fin h) (Fin m) ℂ):
    bothOrdered A E D F=det (colJoin (A*D) (E*F)):=by
  rw [←actual_both_overlap]
  unfold bothOverlap
  simp only [Fintype.card_fin]
  apply (eq_div_iff (by positivity:((n.factorial:ℂ)*(m.factorial:ℂ))≠0)).mpr
  symm
  change (∑ f:Fin n→Fin l,∑ g:Fin m→Fin h,gradedProduct A E D F f g)=_
  rw [sum_by_occupation (fun f=>∑ g:Fin m→Fin h,gradedProduct A E D F f g)
      (fun f H=>sum_eq_zero (fun g _=>graded_left_zero A E D F f g H))
      (fun f σ=>sum_congr rfl (fun g _=>graded_left_invariant A E D F f g σ))]
  have O(s:SiteSet n l):(∑ g:Fin m→Fin h,gradedProduct A E D F (sorted s) g)=
      (m.factorial:ℂ)*∑ t:SiteSet m h,gradedProduct A E D F (sorted s) (sorted t):=
    sum_by_occupation _ (fun g N=>graded_right_zero A E D F (sorted s) g N)
      (fun g τ=>graded_right_invariant A E D F (sorted s) g τ)
  simp_rw [O]
  rw [←mul_sum]
  unfold bothOrdered
  ring

#print axioms both_ordered_det
end AdS5CFT4.Perturbative.FermionBridge
