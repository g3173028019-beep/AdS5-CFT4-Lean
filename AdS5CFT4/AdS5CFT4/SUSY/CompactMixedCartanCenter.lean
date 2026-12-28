import AdS5CFT4.SUSY.CompactMixedCenter
/-! Actual center-free scalar and odd matrix creation operators.
Each is annihilator-orthogonal and retains adjoint covariance. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def cartBC{N:ℕ}(i j:Fin N):Op N:=BC (i,j)-(if i=j then (N:ℂ)⁻¹ • TB N else 0)
def cartFC{N:ℕ}(i j:Fin N):Op N:=FC (i,j)-(if i=j then (N:ℂ)⁻¹ • TF N else 0)

lemma trace_cov{N:ℕ}(a b:Fin N)(X:Fin N→Fin N→Op N)(h:upperCov a b X):
    comm (G a b) (∑i:Fin N,X i i)=0:=by
  unfold upperCov at h
  apply LinearMap.ext;intro v
  simp only [comm_sumR,h,LinearMap.sum_apply,LinearMap.sub_apply,ite_op_read,Finset.sum_sub_distrib,LinearMap.zero_apply]
  simp [Finset.sum_ite_eq']

lemma G_TB{N:ℕ}(a b:Fin N):comm (G a b) (TB N)=0:=
  trace_cov a b (fun i j=>BC (i,j)) (actual_G_BC a b)
lemma G_TF{N:ℕ}(a b:Fin N):comm (G a b) (TF N)=0:=
  trace_cov a b (fun i j=>FC (i,j)) (actual_G_FC a b)
lemma cov_center{N:ℕ}(a b:Fin N)(X:Fin N→Fin N→Op N)(T:Op N)
    (hX:upperCov a b X)(hT:comm (G a b) T=0):
    upperCov a b (fun i j=>X i j-(if i=j then T else 0)):=by
  intro i j
  rw [comm_subR,hX]
  have E:comm (G a b) (if i=j then T else 0)=0:=by
    by_cases e:i=j
    · rw [if_pos e,hT]
    · rw [if_neg e];apply LinearMap.ext;intro v;simp [comm]
  rw [E]
  apply LinearMap.ext;intro v
  simp only [LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,ite_op_read]
  by_cases e:b=i
  · by_cases f:a=j
    · subst i;subst j;simp <;>abel
    · simp [e,f,ite_op_read]
  · by_cases f:a=j
    · simp [e,Ne.symm e,f,ite_op_read]
    · simp [e,f]

theorem cartBC_cov{N:ℕ}(a b:Fin N):upperCov a b cartBC:=by
  apply cov_center a b _ _ (actual_G_BC a b)
  rw [comm_smulR,G_TB,smul_zero]
theorem cartFC_cov{N:ℕ}(a b:Fin N):upperCov a b cartFC:=by
  apply cov_center a b _ _ (actual_G_FC a b)
  rw [comm_smulR,G_TF,smul_zero]

lemma anti_smulR{N:ℕ}(A B:Op N)(z:ℂ):anti A (z • B)=z • anti A B:=by
  apply LinearMap.ext;intro v
  simp only [anti,LinearMap.smul_apply,Module.End.mul_apply,LinearMap.add_apply,map_smul,smul_add]

lemma ZB_TB{N:ℕ}:comm (ZB N) (TB N)=(N:ℂ) • 1:=by
  simp [TB,comm_sumR,ZB_BC,Finset.sum_const,nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
lemma ZF_TF{N:ℕ}:anti (ZF N) (TF N)=(N:ℂ) • 1:=by
  simp [TF,anti_sumR,ZF_FC,Finset.sum_const,Nat.cast_smul_eq_nsmul]
lemma ZB_TF{N:ℕ}:comm (ZB N) (TF N)=0:=by simp [TF,comm_sumR,ZB_FC]
lemma ZF_TB{N:ℕ}:comm (ZF N) (TB N)=0:=by simp [TB,comm_sumR,ZF_BC]
lemma invN_cancel(N:ℕ)(hN:0<N):((N:ℂ)⁻¹*(N:ℂ))=1:=by
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

theorem ZB_cartBC{N:ℕ}(hN:0<N)(i j:Fin N):comm (ZB N) (cartBC i j)=0:=by
  unfold cartBC;rw [comm_subR,ZB_BC]
  by_cases E:i=j
  · rw [if_pos E,if_pos E,comm_smulR,ZB_TB,smul_smul,invN_cancel N hN]
    apply LinearMap.ext;intro v;simp
  · rw [if_neg E,if_neg E];apply LinearMap.ext;intro v;simp [comm]
theorem ZB_cartFC{N:ℕ}(i j:Fin N):comm (ZB N) (cartFC i j)=0:=by
  unfold cartFC;rw [comm_subR,ZB_FC]
  by_cases E:i=j
  · rw [if_pos E,comm_smulR,ZB_TF,smul_zero]
    apply LinearMap.ext;intro v;simp
  · rw [if_neg E];apply LinearMap.ext;intro v;simp [comm]
theorem ZF_cartBC{N:ℕ}(i j:Fin N):comm (ZF N) (cartBC i j)=0:=by
  unfold cartBC;rw [comm_subR,ZF_BC]
  by_cases E:i=j
  · rw [if_pos E,comm_smulR,ZF_TB,smul_zero]
    apply LinearMap.ext;intro v;simp
  · rw [if_neg E];apply LinearMap.ext;intro v;simp [comm]
theorem ZF_cartFC{N:ℕ}(hN:0<N)(i j:Fin N):anti (ZF N) (cartFC i j)=0:=by
  unfold cartFC;rw [anti_subR,ZF_FC]
  by_cases E:i=j
  · rw [if_pos E,if_pos E,anti_smulR,ZF_TF,smul_smul,invN_cancel N hN]
    apply LinearMap.ext;intro v;simp
  · rw [if_neg E,if_neg E];apply LinearMap.ext;intro v;simp [anti]

#print axioms cartBC_cov
#print axioms cartFC_cov
#print axioms ZB_cartBC
#print axioms ZF_cartFC
end AdS5CFT4.SUSY.CompactMixed
