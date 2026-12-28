import AdS5CFT4.SUSY.CompactMixedGauge
/-! Actual endpoint matrix covariance of the two F-term
creation packets and their measured radial adjoints. Sewing
their color indices yields an exactly invariant H on the
real finite-color polynomial Fock space. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
lemma comm_sumR{N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Op N)(A:Op N):
 comm A (∑i∈s,f i)=∑i∈s,comm A (f i):=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sum]
 rw [Finset.sum_sub_distrib]
lemma comm_smulR{N:ℕ}(A B:Op N)(z:ℂ):comm A (z • B)=z • comm A B:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,map_smul,smul_sub]
def upperCov{N:ℕ}(a b:Fin N)(X:Fin N→Fin N→Op N):Prop:=
 ∀i j,comm (G a b) (X i j)=(if b=i then X a j else 0)-(if a=j then X i b else 0)
def lowerCov{N:ℕ}(a b:Fin N)(X:Fin N→Fin N→Op N):Prop:=
 ∀i j,comm (G a b) (X i j)=(if b=j then X i a else 0)-(if a=i then X b j else 0)
lemma ite_op_read{N:ℕ}(c:Prop)[Decidable c](A:Op N)(v:Mix N):
 (if c then A else 0) v=if c then A v else 0:=by
 by_cases E:c
 · rw [if_pos E,if_pos E]
 · rw [if_neg E,if_neg E,LinearMap.zero_apply]
lemma map_ite_packet{N:ℕ}(c:Prop)[Decidable c](A:Op N)(v:Mix N):
 A (if c then v else 0)=if c then A v else 0:=by
 by_cases E:c
 · rw [if_pos E,if_pos E]
 · rw [if_neg E,if_neg E,map_zero]
lemma product_cov{N:ℕ}(a b:Fin N)(X Y:Fin N→Fin N→Op N)
 (hX:upperCov a b X)(hY:upperCov a b Y):
 upperCov a b (fun i j=>∑k:Fin N,X i k*Y k j):=by
 intro i j
 unfold upperCov at hX hY
 apply LinearMap.ext;intro v
 simp only [comm_sumR,comm_mulR,hX,hY,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.add_apply,
  Module.End.mul_apply,map_sub,ite_op_read,map_ite_packet,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 by_cases E:b=i <;>by_cases F:a=j <;>
  simp [E,F,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_sub_distrib] <;>abel
lemma upperCov_sub{N:ℕ}(a b:Fin N)(X Y:Fin N→Fin N→Op N)
 (hX:upperCov a b X)(hY:upperCov a b Y):upperCov a b (fun i j=>X i j-Y i j):=by
 intro i j
 rw [comm_subR,hX,hY]
 by_cases E:b=i <;>by_cases F:a=j <;>simp [E,F] <;>abel
theorem actual_Bplus_cov{N:ℕ}(a b:Fin N):upperCov a b Bplus:=by
 have A:=product_cov a b (fun i j=>BC (i,j)) (fun i j=>FC (i,j)) (actual_G_BC a b) (actual_G_FC a b)
 have B:=product_cov a b (fun i j=>FC (i,j)) (fun i j=>BC (i,j)) (actual_G_FC a b) (actual_G_BC a b)
 have H:=upperCov_sub a b _ _ A B
 intro i j
 have E(i j:Fin N):Bplus i j=(∑k:Fin N,BC (i,k)*FC (k,j))-(∑k:Fin N,FC (i,k)*BC (k,j)):=by
  apply LinearMap.ext;intro v
  simp only [Bplus,LinearMap.sum_apply,LinearMap.sub_apply,Finset.sum_sub_distrib]
 simpa only [E] using H i j
theorem actual_Fplus_cov{N:ℕ}(a b:Fin N):upperCov a b Fplus:=
 product_cov a b (fun i j=>FC (i,j)) (fun i j=>FC (i,j)) (actual_G_FC a b) (actual_G_FC a b)
lemma Adj_zero{N:ℕ}:Adj (0:Op N) 0:=by intro u v;simp
lemma Adj_unique{N:ℕ}{A B C:Op N}(h:Adj A B)(k:Adj A C):B=C:=by
 apply LinearMap.ext
 intro v
 by_contra E
 let d:=B v-C v
 have F:d≠0:=sub_ne_zero.mpr E
 have H:=gram_positive d F
 have J:gram d d=0:=by
  change gram d (B v-C v)=0
  rw [gram_sub_right,←h,←k,sub_self]
 rw [J] at H
 norm_num at H
lemma Adj_ite{N:ℕ}{A B:Op N}(h:Adj A B)(c:Prop)[Decidable c]:
 Adj (if c then A else 0) (if c then B else 0):=by
 by_cases E:c <;>simp [E,h,Adj_zero]
lemma dual_cov{N:ℕ}(a b:Fin N)(X Y:Fin N→Fin N→Op N)
 (hA:∀i j,Adj (X i j) (Y i j))(hX:upperCov b a X):lowerCov a b Y:=by
 intro i j
 have E:=Adj_sub (Adj_mul (G_adjoint b a) (hA i j)) (Adj_mul (hA i j) (G_adjoint b a))
 have F:=Adj_sub (Adj_ite (hA b j) (a=i)) (Adj_ite (hA i a) (b=j))
 rw [←hX i j] at F
 have J:=Adj_unique E F
 unfold comm
 -- adjoints reverse order
 change Y i j*G a b-G a b*Y i j=(if a=i then Y b j else 0)-(if b=j then Y i a else 0) at J
 calc
  _= -(Y i j*G a b-G a b*Y i j):=by abel
  _=_:=by rw [J];abel
theorem actual_Bminus_cov{N:ℕ}(a b:Fin N):lowerCov a b Bminus:=
 dual_cov a b Bplus Bminus mixed_F_adjoint (actual_Bplus_cov b a)
theorem actual_Fminus_cov{N:ℕ}(a b:Fin N):lowerCov a b Fminus:=
 dual_cov a b Fplus Fminus fermion_F_adjoint (actual_Fplus_cov b a)
lemma density_cov{N:ℕ}(a b:Fin N)(X Y:Fin N→Fin N→Op N)
 (hX:upperCov a b X)(hY:lowerCov a b Y):
 comm (G a b) (∑i:Fin N,∑j:Fin N,X i j*Y i j)=0:=by
 unfold upperCov at hX
 unfold lowerCov at hY
 apply LinearMap.ext;intro v
 simp only [comm_sumR,comm_mulR,hX,hY,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.add_apply,
  Module.End.mul_apply,map_sub,ite_op_read,map_ite_packet,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 have A:(∑i:Fin N,∑j:Fin N,if b=i then X a j (Y i j v) else 0)=∑j:Fin N,X a j (Y b j v):=by
  rw [Finset.sum_comm];simp [Finset.sum_ite_eq']
 have B:(∑i:Fin N,∑j:Fin N,if a=j then X i b (Y i j v) else 0)=∑i:Fin N,X i b (Y i a v):=by
  simp [Finset.sum_ite_eq']
 have C1:(∑i:Fin N,∑j:Fin N,if b=j then X i j (Y i a v) else 0)=∑i:Fin N,X i b (Y i a v):=by
  simp [Finset.sum_ite_eq']
 have D:(∑i:Fin N,∑j:Fin N,if a=i then X i j (Y b j v) else 0)=∑j:Fin N,X a j (Y b j v):=by
  rw [Finset.sum_comm];simp [Finset.sum_ite_eq']
 rw [A,B,C1,D,LinearMap.zero_apply]
 abel
theorem actual_G_H{N:ℕ}(a b:Fin N):G a b*H N=H N*G a b:=by
 apply comm_zero.mp
 unfold H Hmixed Hfermion
 rw [comm_smulR,comm_addR,comm_smulR,density_cov a b Bplus Bminus (actual_Bplus_cov a b) (actual_Bminus_cov a b),
  density_cov a b Fplus Fminus (actual_Fplus_cov a b) (actual_Fminus_cov a b)]
 simp
theorem actual_Gauss_stable{N:ℕ}(v:Mix N)(h:∀a b:Fin N,G a b v=0):
 ∀a b:Fin N,G a b (H N v)=0:=by
 intro a b
 have E:=LinearMap.congr_fun (actual_G_H a b) v
 change G a b (H N v)=H N (G a b v) at E
 rwa [h,map_zero] at E
#print axioms actual_Bplus_cov
#print axioms actual_Fminus_cov
#print axioms actual_G_H
#print axioms actual_Gauss_stable
end AdS5CFT4.SUSY.CompactMixed
