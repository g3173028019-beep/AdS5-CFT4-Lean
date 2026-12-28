import AdS5CFT4.SUSY.CompactFlavorPairAlgebra
import AdS5CFT4.SUSY.CompactSU2RadialPhysical
/-! The two actual compact flavor supercharges preserve the
physical finite-color Gauss and center-free conditions. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
theorem actual_flavor_G_T{N:ℕ}(a b:Fin N):comm (G a b) (flavorT N)=0:=
  adj_comm_zero (G_adjoint b a) (actual_flavor_pair_adj N) (G_S b a)

lemma flavor_S_TB(N:ℕ):comm (S N) (TB N)=0:=by
  unfold TB
  simp only [comm_sumR,S_BC,Finset.sum_const_zero]

lemma flavor_S_TF(N:ℕ):anti (S N) (TF N)=TB N:=by
  unfold TF TB
  simp only [anti_sumR,S_FC]

theorem actual_flavor_T_ZB(N:ℕ):comm (flavorT N) (ZB N)=0:=
  adj_comm_zero (actual_flavor_pair_adj N) (TB_adj N) (flavor_S_TB N)

theorem actual_flavor_T_ZF(N:ℕ):anti (ZF N) (flavorT N)=ZB N:=by
  have E:=Adj_add (Adj_mul (actual_flavor_pair_adj N) (TF_adj N))
    (Adj_mul (TF_adj N) (actual_flavor_pair_adj N))
  change Adj (anti (S N) (TF N)) (anti (ZF N) (flavorT N)) at E
  rw [flavor_S_TF] at E
  exact Adj_unique E (TB_adj N)

theorem actual_flavor_T_physical{N:ℕ}{v:Mix N}
    (hg:∀a b:Fin N,G a b v=0)(hb:ZB N v=0)(hf:ZF N v=0):
    (∀a b:Fin N,G a b (flavorT N v)=0)∧ZB N (flavorT N v)=0∧ZF N (flavorT N v)=0:=by
  refine ⟨fun a b=>?_,?_,?_⟩
  · have H:=LinearMap.congr_fun (comm_zero.mp (actual_flavor_G_T a b)) v
    change G a b (flavorT N v)=flavorT N (G a b v) at H
    rwa [hg,map_zero] at H
  · have H:=LinearMap.congr_fun (comm_zero.mp (actual_flavor_T_ZB N)) v
    change flavorT N (ZB N v)=ZB N (flavorT N v) at H
    rw [hb,map_zero] at H
    exact H.symm
  · have H:=LinearMap.congr_fun (actual_flavor_T_ZF N) v
    change ZF N (flavorT N v)+flavorT N (ZF N v)=ZB N v at H
    rwa [hf,hb,map_zero,add_zero] at H

#print axioms actual_flavor_T_ZF
#print axioms actual_flavor_T_physical
end AdS5CFT4.SUSY.CompactMixed
