import AdS5CFT4.SUSY.CompactMixedSU
/-! Physical selected tree-level flavor supercharge
S=Σ Z† Ψˇ (Beisert SU(1|1) inside SU(2|3)).
Its odd action on both actual F-term packets is derived from
CCR/CAR, not assumed from a Ward identity. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def S(N:ℕ):Op N:=∑p:Color N,BC p*FA p
lemma FA_anti{N:ℕ}(p q:Color N):anti (FA p) (FA q)=0:=by
 have E:=Adj_add (Adj_mul (FC_adjoint q) (FC_adjoint p)) (Adj_mul (FC_adjoint p) (FC_adjoint q))
 rw [FC_anti] at E
 exact Adj_unique E Adj_zero
lemma Sterm_BC{N:ℕ}(p q:Color N):comm (BC p*FA p) (BC q)=0:=by
 unfold comm
 have E:BC p*FA p*BC q=BC q*(BC p*FA p):=by
  rw [mul_assoc,←cross_CA q p,←mul_assoc,BC_commute p q,mul_assoc]
 rw [E]
 apply LinearMap.ext;intro v;simp
lemma Sterm_FA{N:ℕ}(p q:Color N):anti (BC p*FA p) (FA q)=0:=by
 unfold anti
 -- commute through the boson before anticommuting the odd pair
 have E:FA q*BC p=BC p*FA q:=(cross_CA p q).symm
 rw [←mul_assoc (FA q) (BC p) (FA p), E]
 have H:=LinearMap.congr_fun (FA_anti p q) 
 apply LinearMap.ext;intro v
 have J:=H v
 change FA p (FA q v)+FA q (FA p v)=0 at J
 change BC p (FA p (FA q v))+BC p (FA q (FA p v))=0
 rw [←map_add,J,map_zero]
lemma Sterm_FC{N:ℕ}(p q:Color N):anti (BC p*FA p) (FC q)=δ p q • BC p:=by
 unfold anti
 have E:FC q*BC p=BC p*FC q:=(cross_BCFC p q).symm
 rw [←mul_assoc,E]
 have H:=LinearMap.congr_fun (FAFC_anti p q)
 apply LinearMap.ext;intro v
 have J:=H v
 change FA p (FC q v)+FC q (FA p v)=δ p q • v at J
 change BC p (FA p (FC q v))+BC p (FC q (FA p v))=δ p q • BC p v
 rw [←map_add,J,map_smul]
lemma Sterm_BA{N:ℕ}(p q:Color N):comm (BC p*FA p) (BA q)= -(δ q p • FA p):=by
 unfold comm
 rw [mul_assoc,←cross_BAFA q p]
 apply LinearMap.ext;intro v
 have E:=LinearMap.congr_fun (BCBA_comm q p) (FA p v)
 change BA q (BC p (FA p v))-BC p (BA q (FA p v))=δ q p • FA p v at E
 change BC p (BA q (FA p v))-BA q (BC p (FA p v))=-(δ q p • FA p v)
 rw [←E]
 abel
theorem S_BC{N:ℕ}(p:Color N):comm (S N) (BC p)=0:=by
 unfold S
 simp only [comm_sumL,Sterm_BC,Finset.sum_const_zero]
theorem S_FA{N:ℕ}(p:Color N):anti (S N) (FA p)=0:=by
 unfold S
 simp only [anti_sumL,Sterm_FA,Finset.sum_const_zero]
theorem S_FC{N:ℕ}(p:Color N):anti (S N) (FC p)=BC p:=by
 unfold S
 simp [anti_sumL,Sterm_FC,δ,ite_smul,Finset.sum_ite_eq']
theorem S_BA{N:ℕ}(p:Color N):comm (S N) (BA p)= -FA p:=by
 apply LinearMap.ext;intro v
 simp only [S,comm_sumL,Sterm_BA,LinearMap.sum_apply,LinearMap.neg_apply,LinearMap.smul_apply,δ,ite_smul]
 simp [Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',ite_op_read]
theorem S_Fplus{N:ℕ}(i j:Fin N):comm (S N) (Fplus i j)=Bplus i j:=by
 unfold Fplus Bplus
 simp only [comm_sumR,comm_mul_odd,S_FC]
theorem S_Bplus{N:ℕ}(i j:Fin N):anti (S N) (Bplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Bplus,anti_sumR,anti_subR,anti_mul_first_even (S N) (BC _),anti_mul_first_odd (S N) (FC _),
  S_BC,S_FC,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
  LinearMap.zero_apply,map_zero,zero_add,sub_zero,sub_self,Finset.sum_const_zero]
theorem S_Fminus{N:ℕ}(i j:Fin N):comm (S N) (Fminus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Fminus,comm_sumR,comm_mul_odd,S_FA,LinearMap.sum_apply,LinearMap.sub_apply,
  Module.End.mul_apply,LinearMap.zero_apply,map_zero,sub_self,Finset.sum_const_zero]
theorem S_Bminus{N:ℕ}(i j:Fin N):anti (S N) (Bminus i j)=(2:ℂ) • Fminus i j:=by
 apply LinearMap.ext;intro v
 simp only [Bminus,Fminus,anti_sumR,anti_subR,anti_mul_first_even (S N) (BA _),anti_mul_first_odd (S N) (FA _),
  S_BA,S_FA,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
  LinearMap.zero_apply,LinearMap.neg_apply,LinearMap.smul_apply,map_zero,map_neg,zero_add,sub_zero,
  neg_sub_neg,zero_sub,Finset.sum_add_distrib]
 rw [two_smul]
 abel_nf
 rw [←Finset.smul_sum]
theorem exact_S_H(N:ℕ):S N*H N=H N*S N:=by
 apply comm_zero.mp
 have E(i j:Fin N):comm (S N) (Bplus i j*Bminus i j)= -(Bplus i j*((2:ℂ) • Fminus i j)):=by
  rw [comm_mul_odd,S_Bplus,S_Bminus]
  apply LinearMap.ext;intro v;simp
 have F(i j:Fin N):comm (S N) (Fplus i j*Fminus i j)=Bplus i j*Fminus i j:=by
  rw [comm_mulR,S_Fplus,S_Fminus]
  apply LinearMap.ext;intro v;simp
 apply LinearMap.ext;intro v
 simp only [H,Hmixed,Hfermion,comm_smulR,comm_addR,comm_sumR,E,F,LinearMap.smul_apply,LinearMap.add_apply,
  LinearMap.sum_apply,LinearMap.neg_apply,Module.End.mul_apply,map_smul,Finset.sum_neg_distrib,
  ←Finset.smul_sum,neg_add_cancel,smul_zero,LinearMap.zero_apply]
#print axioms S_Bminus
#print axioms exact_S_H
end AdS5CFT4.SUSY.CompactMixed
