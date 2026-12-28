import AdS5CFT4.SUSY.CompactFlavorPairIsometry
/-! The genuine boson and fermion number weights on the actual
finite-color paired sectors, hence the classical half-unit
dimension difference of their equal one-loop anomalous energies. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma flavor_NB_adj(N:ℕ):Adj (NB N) (NB N):=by
  unfold NB
  apply Adj_sum
  intro p hp
  exact Adj_mul (BC_adjoint p) (Adj_symm (BC_adjoint p))
lemma flavor_NF_adj(N:ℕ):Adj (NF N) (NF N):=by
  unfold NF
  apply Adj_sum
  intro p hp
  exact Adj_mul (FC_adjoint p) (Adj_symm (FC_adjoint p))

lemma flavor_adj_comm_neg{N:ℕ}{A C D:Op N}(hA:Adj A A)(hC:Adj C D)(h:comm A C=C):
    comm A D= -D:=by
  have E:=Adj_sub (Adj_mul hA hC) (Adj_mul hC hA)
  change Adj (comm A C) (comm D A) at E
  rw [h] at E
  have K:=Adj_unique E hC
  calc
    comm A D= -comm D A:=by unfold comm;abel
    _= -D:=by rw [K]

lemma flavor_NB_BA{N:ℕ}(p:Color N):comm (NB N) (BA p)= -BA p:=
  flavor_adj_comm_neg (flavor_NB_adj N) (BC_adjoint p) (actual_NB_BC p)
lemma flavor_NB_FA{N:ℕ}(p:Color N):comm (NB N) (FA p)=0:=
  adj_comm_zero (flavor_NB_adj N) (FC_adjoint p) (actual_NB_FC p)
lemma flavor_NF_BA{N:ℕ}(p:Color N):comm (NF N) (BA p)=0:=
  adj_comm_zero (flavor_NF_adj N) (BC_adjoint p) (actual_NF_BC p)
lemma flavor_NF_FA{N:ℕ}(p:Color N):comm (NF N) (FA p)= -FA p:=
  flavor_adj_comm_neg (flavor_NF_adj N) (FC_adjoint p) (actual_NF_FC p)

theorem flavor_NB_S(N:ℕ):comm (NB N) (S N)=S N:=by
  unfold S
  simp only [comm_sumR,comm_mulR,actual_NB_BC,flavor_NB_FA,mul_zero,add_zero]
theorem flavor_NF_S(N:ℕ):comm (NF N) (S N)= -S N:=by
  unfold S
  simp only [comm_sumR,comm_mulR,actual_NF_BC,flavor_NF_FA,zero_mul,zero_add]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,Finset.sum_neg_distrib]
theorem flavor_NB_T(N:ℕ):comm (NB N) (flavorT N)= -flavorT N:=by
  rw [flavorT_read]
  simp only [comm_sumR,comm_mulR,actual_NB_FC,flavor_NB_BA,zero_mul,zero_add]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,Finset.sum_neg_distrib]
theorem flavor_NF_T(N:ℕ):comm (NF N) (flavorT N)=flavorT N:=by
  rw [flavorT_read]
  simp only [comm_sumR,comm_mulR,actual_NF_FC,flavor_NF_BA,mul_zero,add_zero]

def flavorD0(N:ℕ):Op N:=NB N+(3/2:ℂ) • NF N

theorem flavorD0_S(N:ℕ):comm (flavorD0 N) (S N)=(-1/2:ℂ) • S N:=by
  unfold flavorD0
  rw [comm_addL,comm_smulL,flavor_NB_S,flavor_NF_S]
  module
theorem flavorD0_T(N:ℕ):comm (flavorD0 N) (flavorT N)=(1/2:ℂ) • flavorT N:=by
  unfold flavorD0
  rw [comm_addL,comm_smulL,flavor_NB_T,flavor_NF_T]
  module

lemma flavor_weight_change{N:ℕ}{A B:Op N}{v:Mix N}{e q:ℂ}
    (h:comm A B=q • B)(hv:A v=e • v):
    A (B v)=(e+q) • B v:=by
  have K:=LinearMap.congr_fun h v
  change A (B v)-B (A v)=q • B v at K
  rw [sub_eq_iff_eq_add,hv,map_smul,←add_smul,add_comm] at K
  exact K

theorem actual_Tpartner_D0{N:ℕ}{l:ℝ}{v:Mix N}{e:ℂ}
    (h:flavorD0 N v=e • v):
    flavorD0 N (Tpartner N l v)=(e+1/2) • Tpartner N l v:=by
  unfold Tpartner
  rw [map_smul,flavor_weight_change (flavorD0_T N) h,smul_comm (flavorScale l) (e+1/2)]
theorem actual_Spartner_D0{N:ℕ}{l:ℝ}{v:Mix N}{e:ℂ}
    (h:flavorD0 N v=e • v):
    flavorD0 N (Spartner N l v)=(e-1/2) • Spartner N l v:=by
  unfold Spartner
  rw [map_smul,flavor_weight_change (flavorD0_S N) h,smul_comm (flavorScale l)]
  congr 2
  ring

theorem actual_Tpartner_NF{N:ℕ}{l:ℝ}{v:Mix N}{f:ℂ}
    (h:NF N v=f • v):
    NF N (Tpartner N l v)=(f+1) • Tpartner N l v:=by
  have K:comm (NF N) (flavorT N)=(1:ℂ) • flavorT N:=by rw [flavor_NF_T,one_smul]
  unfold Tpartner
  rw [map_smul,flavor_weight_change K h,smul_comm (flavorScale l)]

#print axioms actual_Tpartner_D0
#print axioms actual_Spartner_D0
#print axioms actual_Tpartner_NF
end AdS5CFT4.SUSY.CompactMixed
