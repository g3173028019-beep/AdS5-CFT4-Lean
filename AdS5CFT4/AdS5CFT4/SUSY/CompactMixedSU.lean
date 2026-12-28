import AdS5CFT4.SUSY.CompactMixedCenter
/-! Actual mixed SU(N) simultaneous Gauss/center sector is
preserved by the original finite-color one-loop Hamiltonian.
The two types of central fermion parity are kept distinct. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
lemma adj_comm_zero{N:ℕ}{A B C D:Op N}(hA:Adj A B)(hC:Adj C D)(h:comm A C=0):
 comm B D=0:=by
 have E:=Adj_sub (Adj_mul hA hC) (Adj_mul hC hA)
 change Adj (comm A C) (comm D B) at E
 rw [h] at E
 have J:=Adj_unique E Adj_zero
 exact comm_zero.mpr (comm_zero.mp J).symm
lemma adj_anti_zero{N:ℕ}{A B C D:Op N}(hA:Adj A B)(hC:Adj C D)(h:anti A C=0):
 anti B D=0:=by
 have E:=Adj_add (Adj_mul hA hC) (Adj_mul hC hA)
 change Adj (anti A C) (anti D B) at E
 rw [h] at E
 have J:=Adj_unique E Adj_zero
 unfold anti at J ⊢
 rwa [add_comm]
theorem ZB_Bminus{N:ℕ}(i j:Fin N):comm (ZB N) (Bminus i j)=0:=
 adj_comm_zero (TB_adj N) (mixed_F_adjoint i j) (TB_Bplus i j)
theorem ZB_Fminus{N:ℕ}(i j:Fin N):comm (ZB N) (Fminus i j)=0:=
 adj_comm_zero (TB_adj N) (fermion_F_adjoint i j) (TB_Fplus i j)
theorem ZF_Bminus{N:ℕ}(i j:Fin N):anti (ZF N) (Bminus i j)=0:=
 adj_anti_zero (TF_adj N) (mixed_F_adjoint i j) (TF_Bplus i j)
theorem ZF_Fminus{N:ℕ}(i j:Fin N):comm (ZF N) (Fminus i j)=0:=
 adj_comm_zero (TF_adj N) (fermion_F_adjoint i j) (TF_Fplus i j)
theorem ZB_H(N:ℕ):ZB N*H N=H N*ZB N:=by
 apply comm_zero.mp
 unfold H Hmixed Hfermion
 simp only [comm_smulR,comm_addR,comm_sumR,comm_mulR,ZB_Bplus,ZB_Bminus,ZB_Fplus,ZB_Fminus,
   zero_mul,mul_zero,zero_add,Finset.sum_const_zero,smul_zero]
theorem ZF_H(N:ℕ):ZF N*H N=H N*ZF N:=by
 apply comm_zero.mp
 have E(i j:Fin N):comm (ZF N) (Bplus i j*Bminus i j)=0:=by
  rw [comm_mul_odd,ZF_Bplus,ZF_Bminus]
  apply LinearMap.ext;intro v
  simp
 unfold H Hmixed Hfermion
 simp only [comm_smulR,comm_addR,comm_sumR,E,comm_mulR,
   ZF_Fplus,ZF_Fminus,zero_mul,mul_zero,zero_add,Finset.sum_const_zero,smul_zero]
theorem actual_SU_stable{N:ℕ}(v:Mix N)(h:∀a b:Fin N,G a b v=0)
 (hB:ZB N v=0)(hF:ZF N v=0):
 (∀a b:Fin N,G a b (H N v)=0)∧ZB N (H N v)=0∧ZF N (H N v)=0:=by
 refine ⟨actual_Gauss_stable v h,?_,?_⟩
 · have E:=LinearMap.congr_fun (ZB_H N) v
   change ZB N (H N v)=H N (ZB N v) at E
   rwa [hB,map_zero] at E
 · have E:=LinearMap.congr_fun (ZF_H N) v
   change ZF N (H N v)=H N (ZF N v) at E
   rwa [hF,map_zero] at E
#print axioms ZB_H
#print axioms ZF_H
#print axioms actual_SU_stable
end AdS5CFT4.SUSY.CompactMixed
