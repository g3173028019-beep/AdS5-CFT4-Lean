import AdS5CFT4.SUSY.CompactSU2RadialTower
/-! The two actual radial families lie in the same selected
SU(2) Gauss/trace-free quantum polynomial sector. Radial
creation preserves constraints; the independently derived
flavor supercharge maps the physical sector to itself. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
theorem G_R(a b:Fin 2):comm (G a b) R=0:=by
 apply LinearMap.ext;intro v
 simp only [R,comm_addR,comm_mulR,comm_subR,comm_smulR,actual_G_BC,LinearMap.add_apply,LinearMap.sub_apply,
  LinearMap.smul_apply,Module.End.mul_apply,map_sub,map_add,ite_op_read,map_ite_packet,LinearMap.zero_apply]
 fin_cases a <;>fin_cases b <;>norm_num [commute_BC_apply (1,0) (0,1),commute_BC_apply (1,1) (0,0),commute_BC_apply (0,1) (0,0),commute_BC_apply (1,0) (0,0),commute_BC_apply (1,1) (0,1),commute_BC_apply (1,1) (1,0)] <;>module
lemma ZB_R:comm (ZB 2) R=0:=by
 apply LinearMap.ext;intro v
 simp only [ZB,comm_sumL,comm_addL,BA_R,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smul_apply,
   Fin.sum_univ_two,LinearMap.add_apply,ite_op_read,TB,LinearMap.zero_apply]
 norm_num <;>module
lemma ZF_R:comm (ZF 2) R=0:=by unfold ZF;simp only [comm_sumL,FA_R,Finset.sum_const_zero]
lemma GF_hat(a b:Fin 2):
 GF a b=∑k:Fin 2,(FhatC (a,k)*FA (b,k)-FhatC (k,b)*FA (k,a)):=by
 apply LinearMap.ext;intro v
 fin_cases a <;>fin_cases b <;>
  norm_num [GF,FhatC,Fin.sum_univ_two,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
   LinearMap.smul_apply,ite_op_read] <;>module
lemma seed_G(a b:Fin 2):G a b seed=0:=by
 have E:GB a b seed=0:=by
  simp [GB,seed,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,BA_noZ]
 unfold G
 rw [LinearMap.add_apply,E,zero_add,GF_hat]
 simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,true_occupied_action]
 fin_cases a <;>fin_cases b <;>norm_num [proj,δ,Prod.mk.injEq,Fin.sum_univ_two] <;>module
lemma seed_ZB:ZB 2 seed=0:=by simp [ZB,seed,BA_noZ,LinearMap.sum_apply]
lemma seed_ZF:ZF 2 seed=0:=by
 simp only [ZF,seed,LinearMap.sum_apply,LinearMap.add_apply,FA_noZ,top_action,Fin.sum_univ_two]
 norm_num [δ,Prod.mk.injEq,map_neg]
lemma R_preserves{v:Mix 2}(hg:∀a b:Fin 2,G a b v=0)(hb:ZB 2 v=0)(hf:ZF 2 v=0):
 (∀a b:Fin 2,G a b (R v)=0)∧ZB 2 (R v)=0∧ZF 2 (R v)=0:=by
 refine ⟨fun a b=>?_,?_,?_⟩
 · have H:=LinearMap.congr_fun (comm_zero.mp (G_R a b)) v
   change G a b (R v)=R (G a b v) at H
   rwa [hg,map_zero] at H
 · have H:=LinearMap.congr_fun (comm_zero.mp ZB_R) v
   change ZB 2 (R v)=R (ZB 2 v) at H
   rwa [hb,map_zero] at H
 · have H:=LinearMap.congr_fun (comm_zero.mp ZF_R) v
   change ZF 2 (R v)=R (ZF 2 v) at H
   rwa [hf,map_zero] at H
theorem physical_tower(k:ℕ):(∀a b:Fin 2,G a b (tower k)=0)∧ZB 2 (tower k)=0∧ZF 2 (tower k)=0:=by
 induction k with
 | zero=>simpa [tower] using And.intro seed_G (And.intro seed_ZB seed_ZF)
 | succ k ih=>rw [tower_succ];exact R_preserves ih.1 ih.2.1 ih.2.2
lemma G_S{N:ℕ}(a b:Fin N):comm (G a b) (S N)=0:=by
 unfold S
 rw [Fintype.sum_prod_type]
 exact density_cov a b (fun i j=>BC (i,j)) (fun i j=>FA (i,j)) (actual_G_BC a b)
   (dual_cov a b (fun i j=>FC (i,j)) (fun i j=>FA (i,j)) (fun i j=>FC_adjoint (i,j)) (actual_G_FC b a))
lemma ZB_FA{N:ℕ}(p:Color N):comm (ZB N) (FA p)=0:=by
 unfold ZB;rw [comm_sumL]
 apply LinearMap.ext;intro v
 simp only [comm,cross_BAFA,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.zero_apply,
   Module.End.mul_apply,sub_self,Finset.sum_const_zero]
lemma ZF_FA{N:ℕ}(p:Color N):anti (ZF N) (FA p)=0:=by unfold ZF;simp only [anti_sumL,FA_anti,Finset.sum_const_zero]
theorem ZB_S(N:ℕ):comm (ZB N) (S N)=ZF N:=by
 apply LinearMap.ext;intro v
 simp only [S,ZF,comm_sumR,comm_mulR,ZB_FA,ZB_BC,Fintype.sum_prod_type,LinearMap.sum_apply,
  LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply,map_zero,zero_add,add_zero,
  ite_op_read,Module.End.one_apply]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem ZF_S(N:ℕ):anti (ZF N) (S N)=0:=by
 apply LinearMap.ext;intro v
 simp only [S,anti_sumR,anti_mul_first_even,ZF_BC,ZF_FA,LinearMap.sum_apply,LinearMap.add_apply,
   Module.End.mul_apply,LinearMap.zero_apply,map_zero,zero_add,Finset.sum_const_zero]
theorem S_preserves{N:ℕ}{v:Mix N}(hg:∀a b:Fin N,G a b v=0)(hb:ZB N v=0)(hf:ZF N v=0):
 (∀a b:Fin N,G a b (S N v)=0)∧ZB N (S N v)=0∧ZF N (S N v)=0:=by
 refine ⟨fun a b=>?_,?_,?_⟩
 · have H:=LinearMap.congr_fun (comm_zero.mp (G_S a b)) v
   change G a b (S N v)=S N (G a b v) at H
   rwa [hg,map_zero] at H
 · have H:=LinearMap.congr_fun (ZB_S N) v
   change ZB N (S N v)-S N (ZB N v)=ZF N v at H
   rwa [hb,hf,map_zero,sub_zero] at H
 · have H:=LinearMap.congr_fun (ZF_S N) v
   change ZF N (S N v)+S N (ZF N v)=0 at H
   rwa [hf,map_zero,add_zero] at H
theorem physical_partner(k:ℕ):(∀a b:Fin 2,G a b (partner k)=0)∧ZB 2 (partner k)=0∧ZF 2 (partner k)=0:=by
 rw [←actual_radial_partner_S]
 have h:=physical_tower k
 exact S_preserves h.1 h.2.1 h.2.2
#print axioms physical_tower
#print axioms physical_partner
end AdS5CFT4.SUSY.CompactMixed
