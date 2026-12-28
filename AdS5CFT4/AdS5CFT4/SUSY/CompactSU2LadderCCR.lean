import AdS5CFT4.SUSY.CompactSU2RadialAlgebra
import AdS5CFT4.SUSY.CompactMixedNumber
/-! Exact radial creation/annihilation pair for the original centered
rank-two scalar trace on the measured mixed Bose/Fermi packet.
The subtraction of the trace oscillator is retained explicitly. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def L:Op 2:=BA (1,0)*BA (0,1)+BA (0,1)*BA (1,0)+
  (1/2:ℂ) • ((BA (0,0)-BA (1,1))*(BA (0,0)-BA (1,1)))

lemma ladder_Adj_add {A B C D:Op 2}(h:Adj A B)(k:Adj C D):
    Adj (A+C) (B+D):=by
  intro u v
  simp only [LinearMap.add_apply,gram_add_left,gram_add_right,h u v,k u v]

lemma ladder_Adj_half {A B:Op 2}(h:Adj A B):
    Adj ((1/2:ℂ) • A) ((1/2:ℂ) • B):=by
  intro u v
  simp only [LinearMap.smul_apply,gram_smul_left,gram_smul_right,h u v]
  norm_num

theorem actual_L_adjoint:Adj R L:=by
  unfold R L
  exact ladder_Adj_add
    (ladder_Adj_add (Adj_mul (BC_adjoint (0,1)) (BC_adjoint (1,0)))
      (Adj_mul (BC_adjoint (1,0)) (BC_adjoint (0,1))))
    (ladder_Adj_half (Adj_mul (Adj_sub (BC_adjoint (0,0)) (BC_adjoint (1,1)))
      (Adj_sub (BC_adjoint (0,0)) (BC_adjoint (1,1)))))

lemma ladder_BA_BC (p q:Color 2)(v:Mix 2):
    BA p (BC q v)=BC q (BA p v)+(if p=q then v else 0):=by
  have H:=LinearMap.congr_fun (actual_CCR p q) v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,ite_op_read,Module.End.one_apply,
    LinearMap.zero_apply] at H
  rw [sub_eq_iff_eq_add] at H
  exact H.trans (add_comm _ _)

/-- Literal commutator including the independent U(1) oscillator. -/
theorem actual_L_R:
    comm L R=(4:ℂ) • NB 2-(2:ℂ) • (TB 2*ZB 2)+(6:ℂ) • 1:=by
  apply LinearMap.ext
  intro v
  simp only [L,comm_addL,comm_smulL,comm_mulL,comm_subL,BA_R,NB,TB,ZB,
    Fin.sum_univ_two,Fintype.sum_prod_type,LinearMap.sum_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,Module.End.one_apply,
    map_add,map_sub,map_smul,ite_op_read]
  norm_num [Prod.mk.injEq,ladder_BA_BC] <;>module

theorem actual_NB_R:comm (NB 2) R=(2:ℂ) • R:=by
  apply LinearMap.ext
  intro v
  simp only [R,comm_addR,comm_smulR,comm_mulR,comm_subR,actual_NB_BC,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,
    map_add,map_sub,map_smul]
  module

#print axioms actual_L_adjoint
#print axioms actual_L_R
#print axioms actual_NB_R
end AdS5CFT4.SUSY.CompactMixed
