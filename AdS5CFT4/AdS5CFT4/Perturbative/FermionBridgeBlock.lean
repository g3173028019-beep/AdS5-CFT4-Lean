import AdS5CFT4.Perturbative.FermionBridgeOrdered

/-! Three non-BPS legs require distinct sets of allowed fermion
positions on the two bridges. Derive the true two-block determinant
from separate occupations, retaining the actual independent
permutation factors. No unrestricted mixing of the two bridges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Function Equiv Equiv.Perm
variable {I J B C:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

def colJoin(A:Matrix (I⊕J) I ℂ)(E:Matrix (I⊕J) J ℂ):Matrix (I⊕J) (I⊕J) ℂ:=
  fun r=>Sum.elim (A r) (E r)
def bothRead(A:Matrix (I⊕J) B ℂ)(E:Matrix (I⊕J) C ℂ)(f:I→B)(g:J→C):Matrix (I⊕J) (I⊕J) ℂ:=
  colJoin (A.submatrix id f) (E.submatrix id g)

theorem both_expanded(A:Matrix (I⊕J) B ℂ)(E:Matrix (I⊕J) C ℂ)
    (D:Matrix B I ℂ)(F:Matrix C J ℂ):
    det (colJoin (A*D) (E*F))=
      ∑ f:I→B,∑ g:J→C,det (bothRead A E f g)*(∏ i,D (f i) i)*(∏ j,F (g j) j):=by
  have L(σ:Perm (I⊕J)):
      (∏ i:I,(A*D) (σ (.inl i)) i)=
        ∑ f:I→B,∏ i,A (σ (.inl i)) (f i)*D (f i) i:=by
    simp only [Matrix.mul_apply,prod_univ_sum,Fintype.piFinset_univ]
  have R(σ:Perm (I⊕J)):
      (∏ j:J,(E*F) (σ (.inr j)) j)=
        ∑ g:J→C,∏ j,E (σ (.inr j)) (g j)*F (g j) j:=by
    simp only [Matrix.mul_apply,prod_univ_sum,Fintype.piFinset_univ]
  calc
    _=∑ σ:Perm (I⊕J),signedCoeff σ*
        ((∑ f:I→B,∏ i,A (σ (.inl i)) (f i)*D (f i) i)*
         (∑ g:J→C,∏ j,E (σ (.inr j)) (g j)*F (g j) j)):=by
      rw [det_apply']
      simp only [colJoin,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,signedCoeff,L,R]
    _=∑ f:I→B,∑ g:J→C,∑ σ:Perm (I⊕J),signedCoeff σ*
        ((∏ i,A (σ (.inl i)) (f i)*D (f i) i)*
         (∏ j,E (σ (.inr j)) (g j)*F (g j) j)):=by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro f _
      rw [Finset.sum_comm]
    _=_:=by
      apply sum_congr rfl
      intro f _
      apply sum_congr rfl
      intro g _
      rw [det_apply',Finset.sum_mul,Finset.sum_mul]
      apply sum_congr rfl
      intro σ _
      simp only [bothRead,colJoin,Fintype.prod_sum_type,submatrix_apply,id_eq,Sum.elim_inl,
        Sum.elim_inr,signedCoeff,prod_mul_distrib]
      ring

theorem both_permuted(A:Matrix (I⊕J) B ℂ)(E:Matrix (I⊕J) C ℂ)
    (f:I→B)(g:J→C)(σ:Perm I)(τ:Perm J):
    det (bothRead A E (f∘σ) (g∘τ))=
      signedCoeff σ*signedCoeff τ*det (bothRead A E f g):=by
  have H:bothRead A E (f∘σ) (g∘τ)=
      (bothRead A E f g).submatrix id (σ.sumCongr τ):=by
    ext r k
    cases k <;> rfl
  rw [H,det_permute',sign_sumCongr]
  simp [signedCoeff,Units.smul_def]

theorem both_reindex(A:Matrix (I⊕J) B ℂ)(E:Matrix (I⊕J) C ℂ)
    (D:Matrix B I ℂ)(F:Matrix C J ℂ)(σ:Perm I)(τ:Perm J):
    (∑ f:I→B,∑ g:J→C,det (bothRead A E f g)*
      (signedCoeff σ*∏ i,D (f (σ i)) i)*(signedCoeff τ*∏ j,F (g (τ j)) j))=
      ∑ f:I→B,∑ g:J→C,det (bothRead A E f g)*(∏ i,D (f i) i)*(∏ j,F (g j) j):=by
  let U:(I→B)≃(I→B):=σ.symm.arrowCongr (Equiv.refl B)
  let V:(J→C)≃(J→C):=τ.symm.arrowCongr (Equiv.refl C)
  apply Fintype.sum_equiv U
  intro f
  apply Fintype.sum_equiv V
  intro g
  rw [show U f=f∘σ by rfl,show V g=g∘τ by rfl,both_permuted]
  simp only [Function.comp_apply]
  ring

def bothOverlap(A:Matrix (I⊕J) B ℂ)(E:Matrix (I⊕J) C ℂ)
    (D:Matrix B I ℂ)(F:Matrix C J ℂ):ℂ:=
  (∑ f:I→B,∑ g:J→C,det (bothRead A E f g)*det (readB D f)*det (readB F g))/
    (((Fintype.card I).factorial:ℂ)*((Fintype.card J).factorial:ℂ))

theorem actual_both_overlap(A:Matrix (I⊕J) B ℂ)(E:Matrix (I⊕J) C ℂ)
    (D:Matrix B I ℂ)(F:Matrix C J ℂ):
    bothOverlap A E D F=det (colJoin (A*D) (E*F)):=by
  unfold bothOverlap
  apply (div_eq_iff (by positivity:(((Fintype.card I).factorial:ℂ)*((Fintype.card J).factorial:ℂ))≠0)).mpr
  have L(f:I→B):det (readB D f)=∑ σ:Perm I,signedCoeff σ*∏ i,D (f (σ i)) i:=by
    simp [readB,det_apply',signedCoeff]
  have R(g:J→C):det (readB F g)=∑ τ:Perm J,signedCoeff τ*∏ j,F (g (τ j)) j:=by
    simp [readB,det_apply',signedCoeff]
  calc
    _=∑ σ:Perm I,∑ τ:Perm J,∑ f:I→B,∑ g:J→C,
        det (bothRead A E f g)*(signedCoeff σ*∏ i,D (f (σ i)) i)*
          (signedCoeff τ*∏ j,F (g (τ j)) j):=by
      simp_rw [L,R,Finset.mul_sum,Finset.sum_mul]
      let W(f:I→B)(g:J→C)(σ:Perm I)(τ:Perm J):ℂ:=
        det (bothRead A E f g)*(signedCoeff σ*∏ i,D (f (σ i)) i)*
          (signedCoeff τ*∏ j,F (g (τ j)) j)
      change (∑ f:I→B,∑ g:J→C,∑ τ:Perm J,∑ σ:Perm I,W f g σ τ)=
        ∑ σ:Perm I,∑ τ:Perm J,∑ f:I→B,∑ g:J→C,W f g σ τ
      calc
        _=∑ f:I→B,∑ g:J→C,∑ σ:Perm I,∑ τ:Perm J,W f g σ τ:=by
          apply sum_congr rfl;intro f _
          apply sum_congr rfl;intro g _
          rw [Finset.sum_comm]
        _=∑ f:I→B,∑ σ:Perm I,∑ g:J→C,∑ τ:Perm J,W f g σ τ:=by
          apply sum_congr rfl;intro f _
          rw [Finset.sum_comm]
        _=∑ σ:Perm I,∑ f:I→B,∑ g:J→C,∑ τ:Perm J,W f g σ τ:=by rw [Finset.sum_comm]
        _=∑ σ:Perm I,∑ f:I→B,∑ τ:Perm J,∑ g:J→C,W f g σ τ:=by
          apply sum_congr rfl;intro σ _
          apply sum_congr rfl;intro f _
          rw [Finset.sum_comm]
        _=_:=by
          apply sum_congr rfl;intro σ _
          rw [Finset.sum_comm]
    _=∑ _σ:Perm I,∑ _τ:Perm J,det (colJoin (A*D) (E*F)):=by
      apply sum_congr rfl;intro σ _
      apply sum_congr rfl;intro τ _
      rw [both_reindex,←both_expanded]
    _=_:=by simp [Fintype.card_perm,mul_assoc,mul_comm,mul_left_comm]

#print axioms actual_both_overlap
end AdS5CFT4.Perturbative.FermionBridge
