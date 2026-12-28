import AdS5CFT4.Protected.MultiFlavorTraceJMGram
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv
open scoped Classical BigOperators
variable {n:ℕ}
def goodConj(N:ℕ)(c p:P n):Good N (c*p*c⁻¹)≃Good N p where
 toFun u:=⟨u.1∘c,fun i=>by
   have H:=u.2 (c i)
   simpa [Function.comp_def,Equiv.Perm.mul_apply] using H⟩
 invFun v:=⟨v.1∘(c⁻¹:P n),fun i=>by
   have H:=v.2 (c⁻¹ i)
   simpa [Function.comp_def,Equiv.Perm.mul_apply] using H⟩
 left_inv u:=by apply Subtype.ext;funext i;change u.1 (c (c.symm i))=u.1 i;rw [c.apply_symm_apply]
 right_inv v:=by apply Subtype.ext;funext i;change v.1 (c.symm (c i))=v.1 i;rw [c.symm_apply_apply]
lemma W_conj(N:ℕ)(c p:P n):W N (c*p*c⁻¹)=W N p:=by
 unfold W count;exact_mod_cast Fintype.card_congr (goodConj N c p)
lemma sign_conj(c p:P n):sgn (c*p*c⁻¹)=sgn p:=by
 calc _=sgn p*sgn (c*c⁻¹):=by simp only [sgn_mul];ring
      _=_:=by simp [sgn]
def conjPerm(c:P n):P n≃P n where
 toFun p:=c*p*c⁻¹
 invFun p:=c⁻¹*p*c
 left_inv p:=by group
 right_inv p:=by group
def incidence(w:P n→ℂ)(i j:Fin n):ℂ:=∑p:P n,if p i=j then w p else 0
lemma zero_incidence(w:P (n+1)→ℂ)(j:Fin (n+1)):incidence w 0 j=∑e:P n,w (dec j e):=by
 unfold incidence
 conv_lhs=>rw [←Equiv.sum_comp (Equiv.Perm.decomposeFin.symm : Fin (n+1)×P n ≃ P (n+1)),Fintype.sum_prod_type]
 change (∑p:Fin (n+1),∑e:P n,if dec p e 0=j then w (dec p e) else 0)=_
 simp only [dzero]
 rw [sum_eq_single j]
 · simp
 · intro p _ h;simp [h]
 · simp
lemma conjugate_incidence(w:P n→ℂ)(hw:∀c p:P n,w (c*p*c⁻¹)=w p)(c:P n)(i j a:Fin n)(hi:c a=i):incidence w i j=incidence w a (c⁻¹ j):=by
 unfold incidence
 conv_lhs=>rw [←Equiv.sum_comp (conjPerm c)]
 apply sum_congr rfl;intro p _
 change (if (c*p*c⁻¹) i=j then w (c*p*c⁻¹) else 0)=(if p a=c⁻¹ j then w p else 0)
 rw [hw]
 have E:(c*p*c⁻¹) i=j ↔ p a=c⁻¹ j:=by
  rw [←hi];simp only [Equiv.Perm.mul_apply]
  change c (p (c.symm (c a)))=j ↔ p a=c.symm j
  rw [c.symm_apply_apply];exact c.apply_eq_iff_eq_symm_apply
 by_cases h:p a=c⁻¹ j
 · rw [if_pos (E.mpr h),if_pos h]
 · rw [if_neg (fun k=>h (E.mp k)),if_neg h]
lemma zero_W_inc(N:ℕ)(j:Fin (n+1)):incidence (W N) 0 j=if j=0 then (N:ℂ)*row N n else row N n:=by
 rw [zero_incidence]
 refine Fin.cases ?_ ?_ j
 · simp [w_fixed,row,mul_sum]
 · intro k;simp [w_insert,row]
lemma zero_signed_inc(N:ℕ)(j:Fin (n+1)):incidence (fun p=>sgn p*W N p) 0 j=if j=0 then (N:ℂ)*signedRow N n else -signedRow N n:=by
 rw [zero_incidence]
 refine Fin.cases ?_ ?_ j
 · simp [sgn_fixed,w_fixed,signedRow,mul_sum,mul_left_comm]
 · intro k;simp [sgn_insert,w_insert,signedRow,←sum_neg_distrib]
lemma swap0_pos(i:Fin (n+1)):(Equiv.swap 0 i:P (n+1)) 0=i:=by simp
lemma swap0_test(i j:Fin (n+1)):(Equiv.swap 0 i:P (n+1))⁻¹ j=0↔i=j:=by
 change (Equiv.swap 0 i).symm j=0↔i=j
 rw [Equiv.apply_eq_iff_eq_symm_apply]
 simp [eq_comm,swap0_pos]
theorem actual_W_incidence(N:ℕ)(i j:Fin (n+1)):incidence (W N) i j=if i=j then (N:ℂ)*row N n else row N n:=by
 rw [conjugate_incidence (W N) (W_conj N) (Equiv.swap 0 i) i j 0 (swap0_pos i),zero_W_inc]
 simp only [swap0_test]
theorem actual_signed_incidence(N:ℕ)(i j:Fin (n+1)):incidence (fun p=>sgn p*W N p) i j=if i=j then (N:ℂ)*signedRow N n else -signedRow N n:=by
 have H(c p:P (n+1)):sgn (c*p*c⁻¹)*W N (c*p*c⁻¹)=sgn p*W N p:=by rw [sign_conj,W_conj]
 rw [conjugate_incidence _ H (Equiv.swap 0 i) i j 0 (swap0_pos i),zero_signed_inc]
 simp only [swap0_test]
#print axioms actual_W_incidence
#print axioms actual_signed_incidence
end AdS5CFT4.Protected.MultiFlavorJM
