import AdS5CFT4.SUSY.D3WilsonFermionKinetic
import AdS5CFT4.SUSY.D3WilsonFermionRR
/-! Faraggi–Pando Zayas App.B.2 actual ambient covariant derivative
mass terms on the AdS2×S2 D3. In the source sliced orthonormal
unit frames the normal connection is 1/2 sinh(u) ΓμΓ4 or
1/2 cosh(u) ΓiΓ4 (B.42); these are the derivatives of
the ambient cosh/sinh warp factors. RR term retains F5/16 and
positive chirality until the original odd kinetic contraction. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
local instance massRing : Ring M64 := Matrix.instRing
local instance massAlgebra : Algebra ℂ M64 := Matrix.instAlgebra
def extMass(u:ℝ):M64:=
 C0 u*((shU u/2) • (G 0*G 4))+C1 u*((shU u/2) • (G 1*G 4))+
 C2 u*((c u/2) • (G 2*G 4))+C3 u*((c u/2) • (G 3*G 4))
theorem ext_read{u:ℝ}(hu:0<u):extMass u=(T u*T u)*G 4+(c u/shU u) • G 4:=by
 unfold extMass
 simp only [mul_smul_comm,←Matrix.mul_assoc,C0_read hu,C1_read hu,C2_read,C3_read,
  smul_mul_assoc,smul_smul,Matrix.one_mul]
 match_scalars <;>field_simp [s_ne hu] <;>ring

lemma T_VJ(u:ℝ):T u*VJ=VJ*T u:=rotor_even _ _ _ _ VJ_B
lemma sandwich_comm(a:ℂ)(X Y Z:M64)(h:X*Z=Z*X)(k:Y*Z=Z*Y):
 (X*(a • Y)*X)*Z=Z*(X*(a • Y)*X):=by
 simp only [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun M:M64=>a • M)
 calc
  _=X*Y*(X*Z):=by rw [mul_assoc]
  _=X*Y*(Z*X):=by rw [h]
  _=X*(Y*Z)*X:=by simp only [mul_assoc]
  _=X*(Z*Y)*X:=by rw [k]
  _=(X*Z)*Y*X:=by simp only [mul_assoc]
  _=_:=by rw [h];simp only [mul_assoc]
lemma C0_VJ{u:ℝ}(hu:0<u):C0 u*VJ=VJ*C0 u:=by
 rw [C0_rot hu]
 exact sandwich_comm _ _ _ _ (T_VJ u) (VJ_comm 0).symm
lemma C1_VJ{u:ℝ}(hu:0<u):C1 u*VJ=VJ*C1 u:=by
 rw [C1_rot hu]
 exact sandwich_comm _ _ _ _ (T_VJ u) (VJ_comm 1).symm
lemma C2_VJ(u:ℝ):C2 u*VJ=VJ*C2 u:=by
 rw [C2,smul_mul_assoc,mul_smul_comm,VJ_comm]
lemma C3_VJ(u:ℝ):C3 u*VJ=VJ*C3 u:=by
 rw [C3,smul_mul_assoc,mul_smul_comm,VJ_comm]
def rrD(i:Fin 5)(a:ℂ):M64:=(1/16:ℂ) • (RRslash*(a • G i))
lemma rrD_pos(i:Fin 5)(a:ℂ):rrD i a*Pp=(-a/2) • (VJ*G i*Pp):=rr_on_positive _ _
def rrMass(u:ℝ):M64:=C0 u*rrD 0 (c u)+C1 u*rrD 1 (c u)+
 C2 u*rrD 2 (shU u)+C3 u*rrD 3 (shU u)
lemma rr_piece(Cx: M64)(i:Fin 5)(a:ℂ)(h:Cx*VJ=VJ*Cx):
 (Cx*rrD i a)*Pp=(-a/2) • (VJ*(Cx*G i)*Pp):=by
 rw [mul_assoc,rrD_pos,mul_smul_comm]
 rw [←mul_assoc,←mul_assoc,h,mul_assoc];simp only [mul_assoc]
theorem rr_read{u:ℝ}(hu:0<u):rrMass u*Pp=(-(c u/shU u) • (VJ*(T u*T u))-VJ)*Pp:=by
 unfold rrMass
 simp only [add_mul,rr_piece _ _ _ (C0_VJ hu),rr_piece _ _ _ (C1_VJ hu),
  rr_piece _ _ _ (C2_VJ u),rr_piece _ _ _ (C3_VJ u),C0_read hu,C1_read hu,C2_read,C3_read,
  mul_smul_comm,smul_mul_assoc,smul_smul,Matrix.mul_one,sub_mul,neg_mul]
 match_scalars <;>field_simp [s_ne hu] <;>ring
def innerMass(u:ℝ):M64:=(1-K)*G 4*(Tb u*Tb u+(c u/shU u) • 1)
-- The two terms are independently conjugated, with no commutativity
-- assumption on the electric boost and the normal gamma.
lemma normal_sandwich(u:ℝ):T u*(G 4*(Tb u*Tb u+(c u/shU u) • 1))*T u=
 (T u*T u)*G 4+(c u/shU u) • G 4:=by
 have H':T u*G 4=G 4*Tb u:=(T_anti u 4 (by decide)).1
 have J:T u*(G 4*(Tb u*Tb u))*T u=(T u*T u)*G 4:=by
  calc
   _=(T u*G 4)*Tb u*(Tb u*T u):=by simp only [mul_assoc]
   _=T u*(G 4*Tb u):=by rw [Tb_T,Matrix.mul_one,mul_assoc]
   _=_:=by rw [←H',←mul_assoc]
 simp only [mul_add,mul_smul_comm,smul_mul_assoc,add_mul,Matrix.mul_one,J,T_G_anti u 4 (by decide)]
lemma RR_sandwich(u:ℝ):T u*(K*G 4*(Tb u*Tb u+(c u/shU u) • 1))*T u=
 VJ+(c u/shU u) • (VJ*(T u*T u)):=by
 rw [←VJ_K]
 simp only [mul_add,mul_smul_comm,smul_mul_assoc,add_mul,Matrix.mul_one]
 rw [show T u*(VJ*(Tb u*Tb u))*T u=VJ*((T u*Tb u)*(Tb u*T u)) by
   rw [←mul_assoc,T_VJ];noncomm_ring,T_Tb,Tb_T,Matrix.one_mul,Matrix.mul_one]
 rw [show T u*VJ*T u=VJ*(T u*T u) by rw [T_VJ,mul_assoc]]
lemma split_factor{R:Type*}[Ring R](a k g z p:R):
 a*(g*z)*a*p+ -(a*(k*g*z)*a)*p=a*((1-k)*g*z)*a*p:=by noncomm_ring
theorem actual_factor{u:ℝ}(hu:0<u):
 (extMass u+rrMass u)*Pp=T u*innerMass u*T u*Pp:=by
 rw [add_mul,ext_read hu,rr_read hu]
 have H: -(c u/shU u) • (VJ*(T u*T u))-VJ= -(VJ+(c u/shU u) • (VJ*(T u*T u))):=by module
 rw [H,←normal_sandwich,←RR_sandwich]
 unfold innerMass
 exact split_factor (T u) K (G 4) (Tb u*Tb u+(c u/shU u) • 1) Pp
#print axioms ext_read
#print axioms rr_read
#print axioms actual_factor
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
