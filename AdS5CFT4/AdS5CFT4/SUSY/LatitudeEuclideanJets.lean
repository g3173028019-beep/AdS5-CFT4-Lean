import AdS5CFT4.SUSY.LatitudeEuclideanEight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Real coordinate derivatives of the explicit selected Euclidean
RR Killing spinor transports. The radial directions have zero
spin connection in the polar coframe; the angular generator is
the corresponding actual Clifford conjugate. The unselected
transverse geometry/KSE equations are not repeated. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

lemma R_read(x:ℝ)(v:V32):Rrot x *ᵥ v=
 Real.cosh (x/2) • v+Real.sinh (x/2) • (KR *ᵥ v):=by
 rw [Rrot,rot,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 rfl
lemma T_read(x:ℝ)(v:V32):Trot x *ᵥ v=
 Real.cos (x/2) • v+Real.sin (x/2) • (KS *ᵥ v):=by
 rw [Trot,rot,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 rfl
theorem R_jet(x:ℝ)(v:V32):
 HasDerivAt (fun t=>Rrot t *ᵥ v) ((1/2:ℝ) • (KR *ᵥ (Rrot x *ᵥ v))) x:=by
 have H:HasDerivAt (fun t:ℝ=>t/2) (1/2) x:=(hasDerivAt_id' x).div_const 2
 have Cc:=H.cosh
 have Ss:=H.sinh
 simp_rw [R_read]
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,KR_sq,Matrix.one_mulVec]
 convert (Cc.smul_const v).add (Ss.smul_const (KR *ᵥ v)) using 1
 module
theorem T_jet(x:ℝ)(v:V32):
 HasDerivAt (fun t=>Trot t *ᵥ v) ((1/2:ℝ) • (KS *ᵥ (Trot x *ᵥ v))) x:=by
 have H:HasDerivAt (fun t:ℝ=>t/2) (1/2) x:=(hasDerivAt_id' x).div_const 2
 have Cc:=H.cos
 have Ss:=H.sin
 simp_rw [T_read]
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,KS_sq,Matrix.neg_mulVec,Matrix.one_mulVec]
 convert (Cc.smul_const v).add (Ss.smul_const (KS *ᵥ v)) using 1
 module

theorem E_radial_jet(ρ θ:ℝ)(v:V32):
 HasDerivAt (fun x=>ETransport x θ *ᵥ v)
   ((1/2:ℝ) • (KR *ᵥ (ETransport ρ θ *ᵥ v))) ρ:=by
 simpa only [ETransport,←Matrix.mulVec_mulVec] using R_jet ρ (Trot θ *ᵥ v)
theorem E_sphere_jet(ρ θ:ℝ)(v:V32):
 HasDerivAt (fun x=>ETransport ρ x *ᵥ v)
   ((1/2:ℝ) • (KS *ᵥ (ETransport ρ θ *ᵥ v))) θ:=by
 simp_rw [ETransport,R_T_commute,←Matrix.mulVec_mulVec]
 exact T_jet θ (Rrot ρ *ᵥ v)

lemma rot_conjugate_anti(a b ε:ℂ)(G J:M32)(h:G*G=ε • 1)(hJ:G*J= -(J*G)):
 rot a b G*J*rot a (-b) G=(a*a+ε*(b*b)) • J+(2*a*b) • (G*J):=by
 have E:J*rot a (-b) G=rot a b G*J:=by
  unfold rot
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [hJ,neg_smul,smul_neg]
 rw [mul_assoc,E,←mul_assoc,rot_mul,h,smul_smul]
 rw [show a*b+b*a=2*a*b by ring]
 simp only [add_mul,smul_mul_assoc,one_mul]
 module
lemma rot_commute_action(a b:ℂ)(G J:M32)(h:G*J=J*G):rot a b G*J=J*rot a b G:=by
 unfold rot
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h]
lemma R_conjugate_anti(x:ℝ)(J:M32)(h:KR*J= -(J*KR)):
 Rrot x*J*Rrot (-x)=(Real.cosh x:ℂ) • J+(Real.sinh x:ℂ) • (KR*J):=by
 rw [R_neg,Rrot,rot_conjugate_anti _ _ 1 _ _ (by rw [KR_sq,one_smul]) h,one_mul,R_half_cosh,R_half_sinh]
lemma T_conjugate_anti(x:ℝ)(J:M32)(h:KS*J= -(J*KS)):
 Trot x*J*Trot (-x)=(Real.cos x:ℂ) • J+(Real.sin x:ℂ) • (KS*J):=by
 rw [T_neg,Trot,rot_conjugate_anti _ _ (-1) _ _ (by rw [KS_sq,neg_one_smul]) h,
  neg_mul,one_mul,←sub_eq_add_neg,T_half_cos,T_half_sin]
lemma R_conjugate_comm(x:ℝ)(J:M32)(h:KR*J=J*KR):Rrot x*J*Rrot (-x)=J:=by
 rw [Rrot,rot_commute_action _ _ _ _ h,←Rrot,mul_assoc,R_inverse,mul_one]
lemma T_conjugate_comm(x:ℝ)(J:M32)(h:KS*J=J*KS):Trot x*J*Trot (-x)=J:=by
 rw [Trot,rot_commute_action _ _ _ _ h,←Trot,mul_assoc,T_inverse,mul_one]

def KQ:M32:=(-Complex.I) • (va*Q)
def KB:M32:=(-Complex.I) • (va*B)
lemma KR_PQ:KR*(P*Q)=KQ:=by unfold KR KQ;rw [smul_mul_assoc,show (va*P)*(P*Q)=va*(P*P)*Q by noncomm_ring,lg_sq 0,mul_one]
lemma KS_AB:KS*(A*B)=KB:=by unfold KS KB;rw [smul_mul_assoc,show (va*A)*(A*B)=va*(A*A)*B by noncomm_ring,lg_sq 2,mul_one]
def angularConn(ρ θ:ℝ):M32:=
 (Real.cosh ρ:ℂ) • (P*Q)+(Real.cos θ:ℂ) • (A*B)+
 (Real.sinh ρ:ℂ) • KQ+(Real.sin θ:ℂ) • KB

/-- Actual selected azimuthal KSE coefficient in the σ₂=+ sector:
the spin connection gives coshρ Γ₁₂ and cosθ Γ₅₇,
the five-form gives sinhρ KQ and sinθ KB. -/
theorem angular_conjugate(ρ θ:ℝ):
 ETransport ρ θ*(P*Q+A*B)*ETransport (-ρ) (-θ)=angularConn ρ θ:=by
 unfold ETransport angularConn
 rw [R_T_commute (-ρ) (-θ)]
 have A₀:KS*(P*Q)=(P*Q)*KS:=mixed_comm_anti _ _ _ KS_P KS_Q
 have A₁:KR*(P*Q)= -((P*Q)*KR):=mixed_anti_left _ _ _ KR_P KR_Q
 have B₀:KS*(A*B)= -((A*B)*KS):=mixed_anti_right _ _ _ KS_A KS_B
 have B₁:KR*(A*B)=(A*B)*KR:=mixed_comm _ _ _ KR_A KR_B
 have X:(Rrot ρ*Trot θ)*(P*Q)*(Trot (-θ)*Rrot (-ρ))=
  (Real.cosh ρ:ℂ) • (P*Q)+(Real.sinh ρ:ℂ) • KQ:=by
  rw [show (Rrot ρ*Trot θ)*(P*Q)*(Trot (-θ)*Rrot (-ρ))=
      Rrot ρ*(Trot θ*(P*Q)*Trot (-θ))*Rrot (-ρ) by noncomm_ring,
      T_conjugate_comm θ _ A₀,R_conjugate_anti ρ _ A₁,KR_PQ]
 have Y:(Rrot ρ*Trot θ)*(A*B)*(Trot (-θ)*Rrot (-ρ))=
  (Real.cos θ:ℂ) • (A*B)+(Real.sin θ:ℂ) • KB:=by
  rw [R_T_commute ρ θ,←R_T_commute (-ρ) (-θ),
    show (Trot θ*Rrot ρ)*(A*B)*(Rrot (-ρ)*Trot (-θ))=
      Trot θ*(Rrot ρ*(A*B)*Rrot (-ρ))*Trot (-θ) by noncomm_ring,
      R_conjugate_comm ρ _ B₁,T_conjugate_anti θ _ B₀,KS_AB]
 rw [mul_add,add_mul,X,Y]
 abel
lemma AB_PQ_cancel(v:V32)(h:H *ᵥ v=v):(P*Q+A*B) *ᵥ v=0:=by
 rw [Matrix.add_mulVec,AB_on_H _ h,add_neg_cancel]
theorem angular_KSE_zero(ρ θ:ℝ)(v:V32)(h:H *ᵥ v=v):
 angularConn ρ θ *ᵥ (ETransport ρ θ *ᵥ v)=0:=by
 rw [←angular_conjugate,Matrix.mulVec_mulVec,
   show ETransport ρ θ*(P*Q+A*B)*ETransport (-ρ) (-θ)*ETransport ρ θ=
     ETransport ρ θ*(P*Q+A*B)*(ETransport (-ρ) (-θ)*ETransport ρ θ) by noncomm_ring]
 have E:=E_inverse (-ρ) (-θ)
 rw [neg_neg,neg_neg] at E
 rw [E,mul_one,←Matrix.mulVec_mulVec,AB_PQ_cancel _ h,Matrix.mulVec_zero]
#print axioms E_radial_jet
#print axioms E_sphere_jet
#print axioms angular_KSE_zero
end AdS5CFT4.SUSY.IIBSpin.Latitude
