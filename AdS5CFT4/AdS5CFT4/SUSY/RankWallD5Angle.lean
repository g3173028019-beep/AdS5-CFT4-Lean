import AdS5CFT4.SUSY.RankWallD5Gamma
/-! Selected angular frame of the maximal S² in the active
three-plane. The actual KSE angular half-rotation from the
reference radial direction R to the first active scalar axis A
is h=(1+R A)/√2. This is the π/2 rotation of the adapted
two-plane in hep-th/0204054 Eq.(4.13). B,C are the two
orthonormal tangent directions at the selected point. The
source tangent-space four-gamma gate Γ₃Γ₄Γ₈Γ₉ is conjugated
by this *actual* Clifford rotor, giving precisely the
independent Nahm pole projector Γ₃Γ₅Γ₆Γ₇.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall

def angleGen:M32:=R*A
def angleCoeff:ℂ:=((Real.sqrt 2)⁻¹:ℝ)
def angleH:M32:=angleCoeff • (1+angleGen)
def angleInv:M32:=angleCoeff • (1-angleGen)
lemma R_square:R*R=1:=by
 change g10 (.inl 4)*g10 (.inl 4)=_
 rw [g10_sq];norm_num [sig10]
lemma angleGen_sq:angleGen*angleGen= -1:=by
 change gPair (.inl 4) (.inr 0)*gPair (.inl 4) (.inr 0)=_
 rw [gPair_sq (by decide)];norm_num [sig10,neg_one_smul]
lemma angleCoeff_sq:angleCoeff*angleCoeff=(1/2:ℂ):=by
 unfold angleCoeff
 rw [←Complex.ofReal_mul,←pow_two,inv_pow,Real.sq_sqrt (by norm_num)]
 norm_num
lemma angle_inverse:angleInv*angleH=1:=by
 rw [angleInv,angleH,smul_mul_assoc,mul_smul_comm,smul_smul,angleCoeff_sq,
  show (1-angleGen)*(1+angleGen)=1-angleGen*angleGen by noncomm_ring,angleGen_sq,sub_neg_eq_add,←two_smul ℂ (1:M32)]
 simp [smul_smul]
lemma angle_inj:Function.Injective (fun v:V32=>angleH *ᵥ v):=by
 intro v w E
 have H:=congrArg (fun x:V32=>angleInv *ᵥ x) E
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,angle_inverse,Matrix.one_mulVec,Matrix.one_mulVec] at H
lemma R_h:R*angleH=angleH*A:=by
 unfold angleH angleGen
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,
  show R*(R*A)=A by rw [←mul_assoc,R_square,one_mul],
  show R*A*A=R by rw [mul_assoc,w_sq 1,mul_one],add_comm]
lemma N_gen:N*angleGen=angleGen*N:=
 gPair_comm_g (.inl 3) (.inl 4) (.inr 0) (by decide) (by decide)
lemma S_gen:Sb*angleGen=angleGen*Sb:=
 pair_pair (.inr 1) (.inr 2) (.inl 4) (.inr 0) (by decide) (by decide) (by decide) (by decide)
lemma N_h:N*angleH=angleH*N:=by
 unfold angleH
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,N_gen]
lemma S_h:Sb*angleH=angleH*Sb:=by
 unfold angleH
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,S_gen]
lemma actual_angle_gate:(Lb*Sb)*angleH=angleH*wallH:=by
 unfold Lb wallH
 change ((N*R)*Sb)*angleH=angleH*((N*A)*Sb)
 calc
  _=(N*R)*(Sb*angleH):=by noncomm_ring
  _=(N*R)*(angleH*Sb):=by rw [S_h]
  _=N*(R*angleH)*Sb:=by noncomm_ring
  _=N*(angleH*A)*Sb:=by rw [R_h]
  _=(N*angleH)*A*Sb:=by noncomm_ring
  _=(angleH*N)*A*Sb:=by rw [N_h]
  _=_:=by noncomm_ring
lemma angle_real:realOperator angleH:=
 realOp_real_smul ((Real.sqrt 2)⁻¹) (1+angleGen)
  (realOp_add realOp_one (realOp_mul (realOp_GA 4) (w_real 1)))

theorem source_tangent_dictionary(q:ℝ)(w:V32)(hw:majoranaC w=w):
 d5K P Lb Sb q (pLift P (angleH *ᵥ w))=pLift P (angleH *ᵥ w)↔wallH *ᵥ w= -w:=by
 have H:majoranaC (angleH *ᵥ w)=angleH *ᵥ w:=by rw [angle_real,hw]
 rw [actual_D5_tangent q _ H,Matrix.mulVec_mulVec,actual_angle_gate,←Matrix.mulVec_mulVec,
   ←Matrix.mulVec_neg,angle_inj.eq_iff]
#print axioms angle_inverse
#print axioms actual_angle_gate
#print axioms source_tangent_dictionary
end AdS5CFT4.SUSY.IIBSpin.RankWall
