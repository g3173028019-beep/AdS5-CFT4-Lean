import AdS5CFT4.SUSY.D3WilsonFermionBoost
/-! The four explicit kinetic Clifford coefficients of the original
electric inverse (source B.39–B.41), in unit AdS2×S2 frames.
They are two-sided boost products, not similarity conjugates. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
local instance : Ring M64 := Matrix.instRing
local instance : Algebra ℂ M64 := Matrix.instAlgebra
def C0(u:ℝ):M64:=(-c u/(shU u)^2) • G 0+(1/(shU u)^2) • (twist*G 1)
def C1(u:ℝ):M64:=(c u/(shU u)^2) • G 1-(1/(shU u)^2) • (twist*G 0)
def C2(u:ℝ):M64:=(1/shU u) • G 2
def C3(u:ℝ):M64:=(1/shU u) • G 3
lemma T_G_comm(u:ℝ)(i:Fin 5)(h:i=0∨i=1):T u*G i*T u=(T u*T u)*G i:=by
 rw [mul_assoc,←T_comm u i h,←mul_assoc]
lemma T_G_anti(u:ℝ)(i:Fin 5)(h:i≠0∧i≠1):T u*G i*T u=G i:=by
 rw [(T_anti u i h).1,mul_assoc,Tb_T,Matrix.mul_one]
lemma C0_rot{u:ℝ}(hu:0<u):C0 u=T u*((-1/shU u) • G 0)*T u:=by
 unfold C0
 rw [mul_smul_comm,smul_mul_assoc,T_G_comm u 0 (by simp),T_sq hu,sub_mul,smul_mul_assoc,
  smul_mul_assoc,Matrix.one_mul,B0,smul_sub,smul_smul,smul_smul]
 have S:=s_ne hu
 rw [show (-1/shU u)*(c u/shU u)= -c u/(shU u)^2 by field_simp [S],
  show (-1/shU u)*(1/shU u)= -(1/(shU u)^2) by field_simp [S]]
 module
lemma C1_rot{u:ℝ}(hu:0<u):C1 u=T u*((1/shU u) • G 1)*T u:=by
 unfold C1
 rw [mul_smul_comm,smul_mul_assoc,T_G_comm u 1 (by simp),T_sq hu,sub_mul,smul_mul_assoc,
  smul_mul_assoc,Matrix.one_mul,B1,smul_sub,smul_smul,smul_smul]
 have S:=s_ne hu
 rw [show (1/shU u)*(c u/shU u)=c u/(shU u)^2 by field_simp [S],
  show (1/shU u)*(1/shU u)=1/(shU u)^2 by field_simp [S]]
lemma C2_rot(u:ℝ):C2 u=T u*((1/shU u) • G 2)*T u:=by
 rw [mul_smul_comm,smul_mul_assoc,T_G_anti u 2 (by decide),C2]
lemma C3_rot(u:ℝ):C3 u=T u*((1/shU u) • G 3)*T u:=by
 rw [mul_smul_comm,smul_mul_assoc,T_G_anti u 3 (by decide),C3]
lemma C0_read{u:ℝ}(hu:0<u):C0 u*G 0=(1/shU u) • (T u*T u):=by
 rw [C0_rot hu,mul_smul_comm,smul_mul_assoc,T_G_comm u 0 (by simp),smul_mul_assoc,
  mul_assoc,G_sq]
 norm_num [η,smul_neg,neg_smul] <;> module
lemma C1_read{u:ℝ}(hu:0<u):C1 u*G 1=(1/shU u) • (T u*T u):=by
 rw [C1_rot hu,mul_smul_comm,smul_mul_assoc,T_G_comm u 1 (by simp),smul_mul_assoc,
  mul_assoc,G_sq]
 norm_num [η]
lemma C2_read(u:ℝ):C2 u*G 2=(1/shU u) • 1:=by
 rw [C2,smul_mul_assoc,G_sq];norm_num [η]
lemma C3_read(u:ℝ):C3 u*G 3=(1/shU u) • 1:=by
 rw [C3,smul_mul_assoc,G_sq];norm_num [η]
#print axioms C0_rot
#print axioms C1_rot
#print axioms C0_read
#print axioms C2_read
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
