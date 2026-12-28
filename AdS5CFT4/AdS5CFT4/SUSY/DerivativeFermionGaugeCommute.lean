import AdS5CFT4.SUSY.DerivativeFermionGauge
/-! Extend selected gauge covariance from each original matrix
letter through the actual Pauli exterior products to the
entire finite Fock space. Then prove the joining charge's
covariance from the *same* radial adjoint. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.DerivativeFermion
lemma GQ_Φ_comm{K N:ℕ}(a b i j:Fin N)(m:ℕ)(h:m≤K)(w:Fock K N):
 G a b (Q K N (Φ K N m i j*w))-Q K N (G a b (Φ K N m i j*w))=
 -(Φ K N m i j*(G a b (Q K N w)-Q K N (G a b w))):=by
 rw [Qmat_dΦ_mul_left h,map_sub,G_dΦ_left,G_Φ_left,G_Φ_left,map_add]
 unfold commEntry
 simp only [sub_mul,ite_mul,zero_mul,map_sub]
 by_cases E:b=i <;> by_cases F:a=j <;>
   simp only [E,F,if_true,if_false,Qmat_dΦ_mul_left h,map_zero,mul_sub,mul_neg,neg_mul] <;>abel
lemma GQ_letter_comm{K N:ℕ}(a b:Fin N)(p:Mode K N)(w:Fock K N):
 G a b (Q K N (χ p*w))-Q K N (G a b (χ p*w))=
 -(χ p*(G a b (Q K N w)-Q K N (G a b w))):=by
 rcases p with ⟨m,i,j⟩
 have E:=GQ_Φ_comm a b i j (m.val+1) (show m.val+1≤K by omega) w
 rwa [show Φ K N (m.val+1)=ψ K N m.val from rfl,ψ_read m.isLt] at E
lemma GQ_iota_comm{K N:ℕ}(a b:Fin N)(v:Vec K N)(w:Fock K N):
 G a b (Q K N (ExteriorAlgebra.ι ℂ v*w))-Q K N (G a b (ExteriorAlgebra.ι ℂ v*w))=
 -(ExteriorAlgebra.ι ℂ v*(G a b (Q K N w)-Q K N (G a b w))):=by
 conv_lhs=>rw [basis_span v]
 conv_rhs=>rw [basis_span v]
 have E(p:Mode K N):ExteriorAlgebra.ι ℂ (basis p)=χ p:=rfl
 simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,E,←Finset.sum_sub_distrib,←smul_sub,
   GQ_letter_comm,smul_neg,Finset.sum_neg_distrib]
theorem GQ_all{K N:ℕ}(a b:Fin N)(w:Fock K N):
 G a b (Q K N w)-Q K N (G a b w)=0:=by
 induction w using CliffordAlgebra.left_induction with
 | algebraMap r=>simp [Algebra.algebraMap_eq_smul_one,G_vac,Q_vac]
 | add u v hu hv=>
   simp only [map_add]
   have A:G a b (Q K N u)=Q K N (G a b u):=sub_eq_zero.mp hu
   have B:G a b (Q K N v)=Q K N (G a b v):=sub_eq_zero.mp hv
   rw [A,B,sub_self]
 | ι_mul w v hw=>
   change G a b (Q K N (ExteriorAlgebra.ι ℂ v*w))-Q K N (G a b (ExteriorAlgebra.ι ℂ v*w))=0
   rw [GQ_iota_comm,hw,mul_zero,neg_zero]
theorem GQ_comm{K N:ℕ}(a b:Fin N):G (K:=K) a b*Q K N=Q K N*G a b:=by
 apply LinearMap.ext
 intro w
 exact sub_eq_zero.mp (GQ_all a b w)
lemma same_mode_CA_adjoint{K N:ℕ}(m:Fin K)(i j a b:Fin N):
 Adj (C (m,i,j)*A (m,a,b)) (C (m,a,b)*A (m,i,j)):=by
 have E:=Adj_mul (C_Adj (N:=N) (m,i,j)) (A_Adj (N:=N) (m,a,b))
 have F:(mjWeight (N:=N) (m,a,b):ℂ)≠0:=by
   unfold mjWeight radialWeight
   exact_mod_cast (show (1/(m.val+1:ℝ))≠0 by positivity)
 have R: mjWeight (N:=N) (m,i,j)=mjWeight (N:=N) (m,a,b):=rfl
 rw [R,smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ F,one_smul] at E
 exact E
lemma gram_sub_right{K N:ℕ}(u v w:Fock K N):gram u (v-w)=gram u v-gram u w:=by
 change gramRight u (v-w)=_
 rw [map_sub];rfl
lemma gram_sub_left{K N:ℕ}(u v w:Fock K N):gram (u-v) w=gram u w-gram v w:=by
 have E:=congrArg (starRingEnd ℂ) (gram_sub_right w u v)
 simpa only [starRingEnd_apply,gram_hermitian,map_sub] using E
lemma Adj_sub{K N:ℕ}{A B C D:Op K N}(h:Adj A B)(k:Adj C D):Adj (A-C) (B-D):=by
 intro u v
 simp only [LinearMap.sub_apply,gram_sub_left,gram_sub_right]
 rw [h u v,k u v]
theorem G_adjoint{K N:ℕ}(a b:Fin N):Adj (G (K:=K) a b) (G b a):=by
 unfold G
 apply Adj_sum;intro m _
 apply Adj_sum;intro k _
 exact Adj_sub (same_mode_CA_adjoint m a k b k) (same_mode_CA_adjoint m k b k a)
lemma Adj_unique_right{K N:ℕ}{A B C:Op K N}(h:Adj A B)(k:Adj A C):B=C:=by
 apply LinearMap.ext
 intro v
 let d:=B v-C v
 by_contra E
 have F:d≠0:=sub_ne_zero.mpr E
 have H:=gram_positive d F
 have J:gram d d=0:=by
  change gram d (B v-C v)=0
  rw [gram_sub_right,←h,←k,sub_self]
 rw [J] at H
 norm_num at H
theorem GQplus_comm{K N:ℕ}(a b:Fin N):G (K:=K) a b*Qplus K N=Qplus K N*G a b:=by
 apply Adj_unique_right (A:=G b a*Q K N)
 · rw [GQ_comm]
   exact Adj_mul (actual_Q_adjoint K N) (G_adjoint b a)
 · exact Adj_mul (G_adjoint b a) (actual_Q_adjoint K N)
theorem Gauss_preservation{K N:ℕ}(w:Fock K N)(hw:∀a b:Fin N,G a b w=0):
 (∀a b:Fin N,G a b (Q K N w)=0)∧(∀a b:Fin N,G a b (Qplus K N w)=0)∧
 (∀a b:Fin N,G a b (rawH K N w)=0):=by
 have A(a b:Fin N):G a b (Q K N w)=0:=by
  have E:=LinearMap.congr_fun (GQ_comm (K:=K) a b) w
  change G a b (Q K N w)=Q K N (G a b w) at E
  rwa [hw,map_zero] at E
 have B(a b:Fin N):G a b (Qplus K N w)=0:=by
  have E:=LinearMap.congr_fun (GQplus_comm (K:=K) a b) w
  change G a b (Qplus K N w)=Qplus K N (G a b w) at E
  rwa [hw,map_zero] at E
 refine ⟨A,B,fun a b=>?_⟩
 have HA:=LinearMap.congr_fun (GQplus_comm (K:=K) a b) (Q K N w)
 have HB:=LinearMap.congr_fun (GQ_comm (K:=K) a b) (Qplus K N w)
 change G a b (Qplus K N (Q K N w))=Qplus K N (G a b (Q K N w)) at HA
 change G a b (Q K N (Qplus K N w))=Q K N (G a b (Qplus K N w)) at HB
 simp only [rawH,LinearMap.add_apply,Module.End.mul_apply,map_add,HA,HB,A,B,map_zero,zero_add]
#print axioms GQ_comm
#print axioms G_adjoint
#print axioms GQplus_comm
#print axioms Gauss_preservation
end AdS5CFT4.SUSY.DerivativeFermion
