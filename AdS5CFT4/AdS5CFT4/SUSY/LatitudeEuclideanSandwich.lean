import AdS5CFT4.SUSY.LatitudeEuclideanRotor
/-! Independent exact reduction of the Euclidean latitude F1
projector through the actual RR Killing-spinor rotors. Decompose
the pullback volume by its two tangent pairs and prove the
terms involving Γ_* cancel on the genuine H=Γ1257 angular
projection. This is the content of the nontrivial algebra in
Faraggi–Moreno Eqs.B.6–B.9. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def JA(d:ℝ):M32:=P*Q+(d:ℂ) • (A*Q)
def JB(d:ℝ):M32:=P*B+(d:ℂ) • (A*B)
lemma eRaw(r s d:ℝ):eRad d*eAng r s=(r:ℂ) • JA d+(s:ℂ) • JB d:=by
 unfold eRad eAng JA JB
 simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,smul_smul,smul_add]
lemma mixed_anti_left(G J K:M32)(h:G*J=J*G)(k:G*K= -(K*G)):
 G*(J*K)= -((J*K)*G):=by rw [←mul_assoc,h,mul_assoc,k,mul_neg,←mul_assoc]
lemma mixed_anti_right(G J K:M32)(h:G*J= -(J*G))(k:G*K=K*G):
 G*(J*K)= -((J*K)*G):=by rw [←mul_assoc,h,neg_mul,mul_assoc,k,←mul_assoc]
lemma mixed_comm(G J K:M32)(h:G*J=J*G)(k:G*K=K*G):
 G*(J*K)=(J*K)*G:=by rw [←mul_assoc,h,mul_assoc,k,←mul_assoc]
lemma mixed_comm_anti(G J K:M32)(h:G*J= -(J*G))(k:G*K= -(K*G)):
 G*(J*K)=(J*K)*G:=by rw [←mul_assoc,h,neg_mul,mul_assoc,k,mul_neg,neg_neg,←mul_assoc]

lemma KR_JA(d:ℝ):KR*JA d= -(JA d*KR):=by
 rw [JA,mul_add,mul_smul_comm,mixed_anti_left _ _ _ KR_P KR_Q,
   mixed_anti_left _ _ _ KR_A KR_Q,smul_neg,←neg_add,add_mul,smul_mul_assoc]
lemma KS_JA(d:ℝ):KS*JA d=JA d*KS:=by
 rw [JA,mul_add,mul_smul_comm,mixed_comm_anti _ _ _ KS_P KS_Q,
   mixed_comm_anti _ _ _ KS_A KS_Q,add_mul,smul_mul_assoc]
lemma KR_JB(d:ℝ):KR*JB d=JB d*KR:=by
 rw [JB,mul_add,mul_smul_comm,mixed_comm _ _ _ KR_P KR_B,
   mixed_comm _ _ _ KR_A KR_B,add_mul,smul_mul_assoc]
lemma KS_JB(d:ℝ):KS*JB d= -(JB d*KS):=by
 rw [JB,mul_add,mul_smul_comm,mixed_anti_right _ _ _ KS_P KS_B,
   mixed_anti_right _ _ _ KS_A KS_B,smul_neg,←neg_add,add_mul,smul_mul_assoc]

lemma JA_transport(ρ θ d:ℝ):
 ETransport ρ θ*JA d*ETransport ρ θ=(Real.cos θ:ℂ) • JA d+(Real.sin θ:ℂ) • (KS*JA d):=by
 unfold ETransport
 rw [R_T_commute ρ θ]
 rw [show (Trot θ*Rrot ρ)*JA d*(Trot θ*Rrot ρ)=
      Trot θ*(Rrot ρ*JA d*(Trot θ*Rrot ρ)) by noncomm_ring,
     ←R_T_commute ρ θ,
     show Trot θ*(Rrot ρ*JA d*(Rrot ρ*Trot θ))=Trot θ*(Rrot ρ*JA d*Rrot ρ)*Trot θ by noncomm_ring,
     R_sandwich_anti ρ _ (KR_JA d),T_sandwich_comm θ _ (KS_JA d)]
lemma JB_transport(ρ θ d:ℝ):
 ETransport ρ θ*JB d*ETransport ρ θ=(Real.cosh ρ:ℂ) • JB d+(Real.sinh ρ:ℂ) • (KR*JB d):=by
 unfold ETransport
 rw [R_T_commute ρ θ]
 rw [show (Trot θ*Rrot ρ)*JB d*(Trot θ*Rrot ρ)=
      (Trot θ*Rrot ρ)*JB d*Trot θ*Rrot ρ by noncomm_ring,
     ←R_T_commute ρ θ,
     show (Rrot ρ*Trot θ)*JB d*Trot θ*Rrot ρ=Rrot ρ*(Trot θ*JB d*Trot θ)*Rrot ρ by noncomm_ring,
     T_sandwich_anti θ _ (KS_JB d),R_sandwich_comm ρ _ (KR_JB d)]

lemma Q_H:Q*H= -(P*A*B):=by
 unfold H
 rw [show Q*(P*Q*A*B)=(Q*P)*Q*A*B by noncomm_ring,
     lg_anti 1 0 (by decide),neg_mul,neg_mul,neg_mul,
     mul_assoc P Q Q,lg_sq 1,mul_one]
lemma APQ:A*(P*Q)=P*Q*A:=by
 rw [←mul_assoc,lg_anti 2 0 (by decide),neg_mul,mul_assoc,lg_anti 2 1 (by decide),mul_neg,neg_neg,←mul_assoc]
lemma cross_factor(d:ℝ):
 KS*JA d+KR*JB d=(-Complex.I) • (va*((P*Q*A+B)+(d:ℂ) • (Q+P*A*B))):=by
 unfold KS KR JA JB
 rw [smul_mul_assoc,smul_mul_assoc,←smul_add]
 apply congrArg (fun M:M32=>(-Complex.I) • M)
 rw [mul_assoc va A,mul_assoc va P,←mul_add]
 apply congrArg (fun M:M32=>va*M)
 simp only [mul_add,mul_smul_comm,←mul_assoc A A Q,lg_sq 2,one_mul,←mul_assoc P P B,lg_sq 0,
   one_mul,APQ,←mul_assoc P A B,smul_add]
 abel
lemma cross_cancel(d:ℝ)(v:V32)(h:H *ᵥ v=v):
 (KS*JA d+KR*JB d) *ᵥ v=0:=by
 rw [cross_factor,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
  Matrix.add_mulVec,Matrix.add_mulVec]
 have E:(P*Q*A) *ᵥ v= -(B *ᵥ v):=by
  have J:=congrArg (fun w:V32=> B *ᵥ w) h
  rw [Matrix.mulVec_mulVec,B_H,lg_anti 1 0 (by decide),neg_mul,Matrix.neg_mulVec] at J
  exact neg_eq_iff_eq_neg.mp J
 have F:(P*A*B) *ᵥ v= -(Q *ᵥ v):=by
  have J:=congrArg (fun w:V32=> Q *ᵥ w) h
  rw [Matrix.mulVec_mulVec,Q_H,Matrix.neg_mulVec] at J
  exact neg_eq_iff_eq_neg.mp J
 rw [E,F,neg_add_cancel,add_neg_cancel,smul_zero,add_zero,Matrix.mulVec_zero,smul_zero]

lemma raw_transport(ρ θ r s d:ℝ):
 ETransport ρ θ*(eRad d*eAng r s)*ETransport ρ θ=
 (r:ℂ) • ((Real.cos θ:ℂ) • JA d+(Real.sin θ:ℂ) • (KS*JA d))+
 (s:ℂ) • ((Real.cosh ρ:ℂ) • JB d+(Real.sinh ρ:ℂ) • (KR*JB d)):=by
 rw [eRaw,mul_add,mul_smul_comm,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc,JA_transport,JB_transport]
theorem projected_transport(ρ θ r s d:ℝ)(hrel:r*Real.sin θ=s*Real.sinh ρ)
 (v:V32)(hh:H *ᵥ v=v):
 (ETransport ρ θ*(eRad d*eAng r s)*ETransport ρ θ) *ᵥ v=
 ((r*Real.cos θ:ℝ):ℂ) • (JA d *ᵥ v)+((s*Real.cosh ρ:ℝ):ℂ) • (JB d *ᵥ v):=by
 rw [raw_transport]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,smul_smul,Complex.ofReal_mul]
 have E:((r:ℂ)*(Real.sin θ:ℂ))=(s:ℂ)*(Real.sinh ρ:ℂ):=by exact_mod_cast hrel
 rw [E]
 have F:(KS*JA d) *ᵥ v+(KR*JB d) *ᵥ v=0:=by rw [←Matrix.add_mulVec,cross_cancel d v hh]
 have J:((s:ℂ)*(Real.sinh ρ:ℂ)) • ((KS*JA d) *ᵥ v)+
   ((s:ℂ)*(Real.sinh ρ:ℂ)) • ((KR*JB d) *ᵥ v)=0:=by rw [←smul_add,F,smul_zero]
 rw [eq_neg_of_add_eq_zero_left J]
 abel
#print axioms cross_cancel
#print axioms projected_transport
end AdS5CFT4.SUSY.IIBSpin.Latitude
