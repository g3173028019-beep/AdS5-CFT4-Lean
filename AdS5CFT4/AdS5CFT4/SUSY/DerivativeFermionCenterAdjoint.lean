import AdS5CFT4.SUSY.DerivativeFermionCenter
/-! The central derivative letters themselves have zero
splitting differential; their weighted adjoint annihilators
therefore anticommute with the joining charge. Actual SU(N)
Gauss and center kernels form a stable simultaneous sector. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
lemma Φ_swap{K N:ℕ}(m n:ℕ)(i j a b:Fin N):
 Φ K N m i j*Φ K N n a b= -(Φ K N n a b*Φ K N m i j):=by
 cases m with
 | zero=>simp [Φ]
 | succ m=>
   cases n with
   | zero=>simp [Φ]
   | succ n=>
     by_cases h:m<K <;>by_cases k:n<K <;>simp [Φ,ψ,h,k] <;>exact letter_swap _ _
lemma trace_pair_swap(K N a b:ℕ):
 trace (Φ K N a*Φ K N b)= -trace (Φ K N b*Φ K N a):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
 calc
  _=∑i:Fin N,∑j:Fin N,-(Φ K N b j i*Φ K N a i j):=
   Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Φ_swap a b i j j i))
  _=_:=by simp only [Finset.sum_neg_distrib];rw [Finset.sum_comm]
theorem trace_split_zero(K N m:ℕ):trace (dΦ K N m)=0:=by
 unfold dΦ conv
 rw [Matrix.trace_smul]
 have A:(∑p∈Finset.antidiagonal m,trace (Φ K N p.1*Φ K N p.2))=
  -(∑p∈Finset.antidiagonal m,trace (Φ K N p.1*Φ K N p.2)):=by
  calc
   _=∑p∈Finset.antidiagonal m,-trace (Φ K N p.2*Φ K N p.1):=
    Finset.sum_congr rfl (fun p _=>trace_pair_swap K N p.1 p.2)
   _=_:=by
     rw [Finset.sum_neg_distrib]
     exact congrArg Neg.neg (Finset.Nat.sum_antidiagonal_swap (n:=m)
       (f:=fun p=>trace (Φ K N p.1*Φ K N p.2)))
 have B:(2:ℂ) • (∑p∈Finset.antidiagonal m,trace (Φ K N p.1*Φ K N p.2))=0:=by
  rw [two_smul];exact add_eq_zero_iff_eq_neg.mpr A
 have H:(∑p∈Finset.antidiagonal m,trace (Φ K N p.1*Φ K N p.2))=0:=
  (smul_eq_zero.mp B).resolve_left (by norm_num)
 rw [Matrix.trace_sum,H,smul_zero]
def Tc{K N:ℕ}(r:Fin K):Op K N:=∑i:Fin N,C (r,i,i)
lemma actual_Tc{K N:ℕ}(r:Fin K)(w:Fock K N):Tc r w=T r*w:=by
 simp [Tc,T,C,LinearMap.sum_apply,Finset.sum_mul]
lemma Q_T_left{K N:ℕ}(r:Fin K)(w:Fock K N):
 Q K N (T r*w)= -(T r*Q K N w):=by
 unfold T
 simp only [Finset.sum_mul,map_sum,actual_Q_left,Finset.sum_sub_distrib]
 have E:(∑i:Fin N,dgen (r,i,i)*w)=0:=by
   rw [←Finset.sum_mul]
   change trace (dΦ K N (r.val+1))*w=0
   rw [trace_split_zero,zero_mul]
 rw [E,zero_sub]
theorem QTc_anticomm{K N:ℕ}(r:Fin K):Q K N*Tc (N:=N) r+Tc r*Q K N=0:=by
 apply LinearMap.ext
 intro w
 simp only [LinearMap.add_apply,Module.End.mul_apply,actual_Tc,Q_T_left,neg_add_cancel,LinearMap.zero_apply]
lemma Tc_adjoint{K N:ℕ}(r:Fin K):Adj (Tc (N:=N) r) ((radialWeight r.val:ℂ) • Z r):=by
 unfold Tc Z
 rw [Finset.smul_sum]
 apply Adj_sum
 intro i _
 exact C_Adj (r,i,i)
lemma Adj_add{K N:ℕ}{A B C D:Op K N}(h:Adj A B)(k:Adj C D):Adj (A+C) (B+D):=by
 intro u v
 simp only [LinearMap.add_apply,gram_add_left,gram_add_right,h u v,k u v]
theorem ZQplus_anticomm{K N:ℕ}(r:Fin K):Z (N:=N) r*Qplus K N+Qplus K N*Z r=0:=by
 let w:ℂ:=radialWeight r.val
 have E:=Adj_add (Adj_mul (actual_Q_adjoint K N) (Tc_adjoint (N:=N) r))
  (Adj_mul (Tc_adjoint (N:=N) r) (actual_Q_adjoint K N))
 rw [QTc_anticomm] at E
 have H:Adj (0:Op K N) 0:=by intro u v;simp
 have A:=Adj_unique_right E H
 change (w • Z r)*Qplus K N+Qplus K N*(w • Z r)=0 at A
 rw [smul_mul_assoc,mul_smul_comm,←smul_add] at A
 exact (smul_eq_zero.mp A).resolve_left (by
   change (radialWeight r.val:ℂ)≠0
   exact_mod_cast (radialWeight_pos r.val).ne')
theorem SU_center_preservation{K N:ℕ}(v:Fock K N)(hz:∀r:Fin K,Z r v=0):
 (∀r:Fin K,Z r (Q K N v)=0)∧(∀r:Fin K,Z r (Qplus K N v)=0)∧
 (∀r:Fin K,Z r (rawH K N v)=0):=by
 have A(r:Fin K):Z r (Q K N v)=0:=by
  have E:=ZQ_all r v
  rwa [hz,map_zero,add_zero] at E
 have B(r:Fin K):Z r (Qplus K N v)=0:=by
  have E:=LinearMap.congr_fun (ZQplus_anticomm (K:=K) (N:=N) r) v
  change Z r (Qplus K N v)+Qplus K N (Z r v)=0 at E
  rwa [hz,map_zero,add_zero] at E
 refine ⟨A,B,fun r=>?_⟩
 have E:=LinearMap.congr_fun (ZQplus_anticomm (K:=K) (N:=N) r) (Q K N v)
 have F:=ZQ_all r (Qplus K N v)
 change Z r (Qplus K N (Q K N v))+Qplus K N (Z r (Q K N v))=0 at E
 rw [A,map_zero,add_zero] at E
 rw [B,map_zero,add_zero] at F
 simp only [rawH,LinearMap.add_apply,Module.End.mul_apply,map_add,E,F,zero_add]
theorem actual_SU_stable{K N:ℕ}(v:Fock K N)
 (hg:∀a b:Fin N,G a b v=0)(hz:∀r:Fin K,Z r v=0):
 ((∀a b:Fin N,G a b (Q K N v)=0)∧(∀r:Fin K,Z r (Q K N v)=0))∧
 ((∀a b:Fin N,G a b (Qplus K N v)=0)∧(∀r:Fin K,Z r (Qplus K N v)=0))∧
 ((∀a b:Fin N,G a b (rawH K N v)=0)∧(∀r:Fin K,Z r (rawH K N v)=0)):=by
 obtain ⟨a,b,c⟩:=Gauss_preservation v hg
 obtain ⟨x,y,z⟩:=SU_center_preservation v hz
 exact ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩⟩
#print axioms trace_split_zero
#print axioms ZQplus_anticomm
#print axioms actual_SU_stable
end AdS5CFT4.SUSY.DerivativeFermion
