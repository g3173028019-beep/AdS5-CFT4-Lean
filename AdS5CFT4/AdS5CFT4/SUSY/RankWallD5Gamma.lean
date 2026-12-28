import AdS5CFT4.SUSY.RankWallD5KappaAlgebra
/-! Instantiate the D5 κ algebra with the actual ten-dimensional
Clifford matrices. Use the oriented source frame with outward
radial Γ₄ and Γ₀ lowered in P=Γ₀Γ₁Γ₂Γ₃. The normalized S²
tangent pair is GS1,GS2, with GS0 the pole's radial scalar
direction. Choice of coordinate orientation and q agrees with
hep-th/0204054 Eq.(4.19) on the calibrated c=0 slice. A change
to the opposite Poincare radial coordinate flips the signed
slope and magnetic orientation together. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall

abbrev R:M32:=GA 4
def P:M32:= -((GA 0*GA 1)*(GA 2*N))
def Lb:M32:=N*R
def Sb:M32:=B*C

lemma gPair_comm_g(i j k:I10)(h:i≠j)(hk:i≠k):
 g10 i*(g10 j*g10 k)=(g10 j*g10 k)*g10 i:=by
 rw [←mul_assoc,g10_anti h,neg_mul,mul_assoc,g10_anti hk,mul_neg,neg_neg,←mul_assoc]
lemma pair_pair(i j k l:I10)(h1:i≠k)(h2:i≠l)(h3:j≠k)(h4:j≠l):
 (g10 i*g10 j)*(g10 k*g10 l)=(g10 k*g10 l)*(g10 i*g10 j):=by
 rw [mul_assoc,gPair_comm_g j k l h3 h4,←mul_assoc,gPair_comm_g i k l h1 h2,mul_assoc]
lemma pair01sq:(GA 0*GA 1)*(GA 0*GA 1)=1:=by
 change gPair (Sum.inl 0) (Sum.inl 1)*gPair (Sum.inl 0) (Sum.inl 1)=_
 rw [gPair_sq (by decide)]
 norm_num [sig10]
lemma pair23sq:(GA 2*N)*(GA 2*N)= -1:=by
 change gPair (Sum.inl 2) (Sum.inl 3)*gPair (Sum.inl 2) (Sum.inl 3)=_
 rw [gPair_sq (by decide)]
 norm_num [sig10,neg_one_smul]
lemma pair01_23:(GA 0*GA 1)*(GA 2*N)=(GA 2*N)*(GA 0*GA 1):=
 pair_pair (.inl 0) (.inl 1) (.inl 2) (.inl 3) (by decide) (by decide) (by decide) (by decide)
lemma P_square:P*P= -1:=by
 unfold P
 rw [neg_mul,mul_neg,neg_neg,
  show ((GA 0*GA 1)*(GA 2*N))*((GA 0*GA 1)*(GA 2*N))=
    (GA 0*GA 1)*((GA 2*N)*(GA 0*GA 1))*(GA 2*N) by noncomm_ring,
  ←pair01_23,show (GA 0*GA 1)*((GA 0*GA 1)*(GA 2*N))*(GA 2*N)=
    ((GA 0*GA 1)*(GA 0*GA 1))*((GA 2*N)*(GA 2*N)) by noncomm_ring,
  pair01sq,pair23sq,one_mul]
lemma L_square:Lb*Lb= -1:=by
 change gPair (.inl 3) (.inl 4)*gPair (.inl 3) (.inl 4)=_
 rw [gPair_sq (by decide)];norm_num [sig10,neg_one_smul]
lemma L_01:Lb*(GA 0*GA 1)=(GA 0*GA 1)*Lb:=
 pair_pair (.inl 3) (.inl 4) (.inl 0) (.inl 1) (by decide) (by decide) (by decide) (by decide)
lemma L_23:Lb*(GA 2*N)= -((GA 2*N)*Lb):=by
 have A:=g10_anti (show (Sum.inl 4:I10)≠.inl 2 by decide)
 change R*GA 2= -(GA 2*R) at A
 have B':=g10_anti (show (Sum.inl 3:I10)≠.inl 2 by decide)
 change N*GA 2= -(GA 2*N) at B'
 have C':=g10_anti (show (Sum.inl 4:I10)≠.inl 3 by decide)
 change R*N= -(N*R) at C'
 unfold Lb
 calc
  _=N*(R*GA 2)*N:=by noncomm_ring
  _= -(N*GA 2*R*N):=by rw [A];noncomm_ring
  _=GA 2*N*(R*N):=by rw [show N*GA 2*R*N=(N*GA 2)*(R*N) by noncomm_ring,B'];noncomm_ring
  _= -((GA 2*N)*(N*R)):=by rw [C'];noncomm_ring
lemma P_L_anti:P*Lb= -(Lb*P):=by
 unfold P
 simp only [neg_mul,mul_neg,neg_neg]
 calc
  _= -(GA 0*GA 1)*(GA 2*N)*Lb:=by noncomm_ring
  _= -(GA 0*GA 1)*((GA 2*N)*Lb):=by noncomm_ring
  _=(GA 0*GA 1)*(Lb*(GA 2*N)):=by rw [L_23];noncomm_ring
  _=((GA 0*GA 1)*Lb)*(GA 2*N):=by noncomm_ring
  _=(Lb*(GA 0*GA 1))*(GA 2*N):=by rw [L_01]
  _=_:=by noncomm_ring
lemma S_01:Sb*(GA 0*GA 1)=(GA 0*GA 1)*Sb:=
 pair_pair (.inr 1) (.inr 2) (.inl 0) (.inl 1) (by decide) (by decide) (by decide) (by decide)
lemma S_23:Sb*(GA 2*N)=(GA 2*N)*Sb:=
 pair_pair (.inr 1) (.inr 2) (.inl 2) (.inl 3) (by decide) (by decide) (by decide) (by decide)
lemma P_S_comm:P*Sb=Sb*P:=by
 unfold P
 rw [neg_mul,mul_neg,mul_assoc,←S_23,←mul_assoc,←S_01,mul_assoc]
lemma P_real:realOperator P:=realOp_neg
 (realOp_mul (realOp_mul (realOp_GA 0) (realOp_GA 1)) (realOp_mul (realOp_GA 2) (w_real 0)))
lemma L_real:realOperator Lb:=realOp_mul (w_real 0) (realOp_GA 4)
lemma S_real:realOperator Sb:=realOp_mul (w_real 2) (w_real 3)

theorem actual_D5_tangent(q:ℝ)(w:V32)(hw:majoranaC w=w):
 d5K P Lb Sb q (pLift P w)=pLift P w↔(Lb*Sb) *ᵥ w= -w:=
 kappa_lift_iff P Lb Sb q P_square L_square P_L_anti P_S_comm P_real L_real S_real w hw

#print axioms P_square
#print axioms P_L_anti
#print axioms actual_D5_tangent
end AdS5CFT4.SUSY.IIBSpin.RankWall
