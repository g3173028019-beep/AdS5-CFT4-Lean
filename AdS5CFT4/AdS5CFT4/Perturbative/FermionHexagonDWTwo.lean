import AdS5CFT4.Perturbative.FermionHexagonLocalR

/-! Actual two-by-two domain-wall graph from Fig.4+6: all four
internal edges are summed over, and boundary left/top fermion,
bottom/right boson are fixed exactly. This is not just checking
a candidate formula at sample rapidities. The genuine four
vertices have exactly two nonzero occupation patterns, whose
polynomial numerators factor for all algebraic x±. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionHexagon
open Finset Matrix

def DW2num(u1 u2 v1 v2:Rap):ℂ:=
  ∑ a:Bool,∑ b:Bool,∑ c:Bool,∑ d:Bool,
    num u1 v1 (a,c) (true,false)*
    num u1 v2 (false,d) (a,false)*
    num u2 v1 (b,true) (true,c)*
    num u2 v2 (false,true) (b,d)

def DW2(u1 u2 v1 v2:Rap):ℂ:=
  ∑ a:Bool,∑ b:Bool,∑ c:Bool,∑ d:Bool,
    vertex u1 v1 (a,c) (true,false)*
    vertex u1 v2 (false,d) (a,false)*
    vertex u2 v1 (b,true) (true,c)*
    vertex u2 v2 (false,true) (b,d)

theorem DW1_actual(u v:Rap):
    vertex u v (false,true) (true,false)=(u.xp-u.xm)/(v.xm-u.xp):=by
  simp [vertex,num,den,div_eq_mul_inv,mul_comm]

theorem two_nonzero_configurations(u1 u2 v1 v2:Rap):
    DW2num u1 u2 v1 v2=
      (u1.xp-u1.xm)*(v2.xp-u1.xm)*(u2.xp-v1.xm)*(u2.xp-u2.xm)+
      (v1.xm-u1.xm)*(u1.xp-u1.xm)*(u2.xp-u2.xm)*(v2.xp-u2.xp):=by
  simp [DW2num,num,Fintype.sum_bool]
  ring

theorem actual_num_factor(u1 u2 v1 v2:Rap):
    DW2num u1 u2 v1 v2=
      (u1.xp-u1.xm)*(u2.xp-u2.xm)*(v2.xp-v1.xm)*(u2.xp-u1.xm):=by
  rw [two_nonzero_configurations]
  ring

theorem actual_DW2_factor(u1 u2 v1 v2:Rap):
    DW2 u1 u2 v1 v2=
      (u1.xp-u1.xm)*(u2.xp-u2.xm)*(v2.xp-v1.xm)*(u2.xp-u1.xm)/
      (den u1 v1*den u1 v2*den u2 v1*den u2 v2):=by
  have E:DW2 u1 u2 v1 v2=DW2num u1 u2 v1 v2*
      ((den u1 v1)⁻¹*(den u1 v2)⁻¹*(den u2 v1)⁻¹*(den u2 v2)⁻¹):=by
    unfold DW2 DW2num
    simp [vertex,num,Fintype.sum_bool]
    ring
  rw [E,actual_num_factor]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

#print axioms actual_DW2_factor
end AdS5CFT4.Perturbative.FermionHexagon
