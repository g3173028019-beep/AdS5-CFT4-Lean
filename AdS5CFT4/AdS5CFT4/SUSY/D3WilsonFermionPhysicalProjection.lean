import AdS5CFT4.SUSY.D3WilsonFermionMass
/-! The κ matrix of source B.51 uses Γ01⊗σ3, **not**
Γ01 Γ11⊗σ3. The image of the contracted derivative has
negative Weyl chirality, and on that image the correct rotor
inverse changes sign. This is essential in B.52–B.54. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
local instance projRing : Ring M64 := Matrix.instRing
local instance projAlgebra : Algebra ℂ M64 := Matrix.instAlgebra
def kappa(u:ℝ):M64:= -K*((c u/shU u) • 1-(1/shU u) • bareB)
lemma kappa_neg{u:ℝ}(hu:0<u)(Y:M64)(h:chi*Y= -Y):kappa u*Y= -(K*(Tb u*Tb u)*Y):=by
 have H:bareB*Y= -(B*Y):=by rw [←bare_chi,mul_assoc,h,mul_neg,neg_neg]
 have E:((c u/shU u) • (1:M64)-(1/shU u) • bareB)*Y=(Tb u*Tb u)*Y:=by
  rw [Tb_sq hu,sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,H,smul_neg,sub_neg_eq_add]
 calc
  _= -(K*(((c u/shU u) • (1:M64)-(1/shU u) • bareB)*Y)):=by unfold kappa;simp only [neg_mul,mul_assoc]
  _=_:=by rw [E,←mul_assoc]
lemma chiT(u:ℝ)(Y:M64)(h:chi*Y= -Y):chi*(T u*Y)= -(T u*Y):=by
 rw [←mul_assoc,←T_chi,mul_assoc,h,mul_neg]
lemma kappa_rot{u:ℝ}(hu:0<u)(Y:M64)(h:chi*Y= -Y):
 (1-kappa u)*(T u*Y)=T u*((1+K)*Y):=by
 have E:=kappa_neg hu (T u*Y) (chiT u Y h)
 rw [sub_mul,Matrix.one_mul,E,sub_neg_eq_add]
 have H:K*(Tb u*Tb u)*(T u*Y)=(T u*K)*Y:=by
  calc
   _=(K*Tb u)*(Tb u*T u)*Y:=by simp only [mul_assoc]
   _=_:=by rw [Tb_T,Matrix.mul_one,←(T_K u).1]
 rw [H,add_mul,Matrix.one_mul,mul_add,mul_assoc]
lemma Tb_chi(u:ℝ):chi*Tb u=Tb u*chi:=by
 unfold Tb Tb0
 rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
  Matrix.mul_one,Matrix.one_mul,B_chi]
lemma odd_between{R:Type*}[Ring R](C A X D:R)(h:C*A=A*C)(k:C*X= -(X*C))(l:C*D=D*C):
 C*(A*X*D)= -((A*X*D)*C):=by
 calc
  _=(C*A)*X*D:=by simp only [mul_assoc]
  _=A*(C*X)*D:=by rw [h,mul_assoc A C X]
  _= -(A*X*(C*D)):=by rw [k];noncomm_ring
  _=_:=by rw [l];noncomm_ring
lemma inner_odd(u:ℝ):chi*innerMass u= -(innerMass u*chi):=by
 have E:chi*(1-K)=(1-K)*chi:=by rw [mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one,K_chi]
 have F:chi*(Tb u*Tb u+(c u/shU u) • 1)=(Tb u*Tb u+(c u/shU u) • 1)*chi:=by
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,Matrix.one_mul,Matrix.mul_one,
   ←mul_assoc,Tb_chi,mul_assoc,Tb_chi,←mul_assoc]
 exact odd_between chi (1-K) (G 4) _ E (G_chi 4) F
lemma negative_packet{R:Type*}[Ring R](C X T P:R)(h:C*X= -(X*C))(k:C*T=T*C)(l:C*P=P):
 C*(X*T*P)= -(X*T*P):=by
 calc
  _=(C*X)*T*P:=by simp only [mul_assoc]
  _= -(X*(C*T)*P):=by rw [h];noncomm_ring
  _=_:=by rw [k];simp only [mul_assoc,l]
lemma inner_neg(u:ℝ):chi*(innerMass u*T u*Pp)= -(innerMass u*T u*Pp):=
 negative_packet _ _ _ _ (inner_odd u) (T_chi u).symm chiPp
lemma annihilate_inner{R:Type*}[Ring R](K G W T P:R)(h:K*K=1):
 (1+K)*(((1-K)*G*W)*T*P)=0:=by
 have E:(1+K)*(1-K)=0:=by simp only [mul_sub,add_mul,one_mul,mul_one,h];abel
 rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,E];simp
theorem projected_mass{u:ℝ}(hu:0<u):
 (1-kappa u)*(extMass u+rrMass u)*Pp=0:=by
 rw [mul_assoc,actual_factor hu]
 have E:T u*innerMass u*T u*Pp=T u*(innerMass u*T u*Pp):=by simp only [mul_assoc]
 rw [E,kappa_rot hu _ (inner_neg u)]
 have H:(1+K)*(innerMass u*T u*Pp)=0:=
  annihilate_inner K (G 4) (Tb u*Tb u+(c u/shU u) • 1) (T u) Pp K_sq
 rw [H,Matrix.mul_zero]
#print axioms kappa_neg
#print axioms kappa_rot
#print axioms projected_mass
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
