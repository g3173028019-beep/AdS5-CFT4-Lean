import AdS5CFT4.Gauge.KKNonlinearTProjection
/-! Exact scalar deformation trace and squared trace of the
actual ambient tangent projector. All rank-one contractions
are ordinary real matrix traces; the underlying metric inverse
is the independently checked tangent Schur complement. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators Matrix
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem rank_trace(u v:ι→ℝ)(M:PMat ι):
    (vecMulVec u v*M).trace=v ⬝ᵥ M*ᵥu:=by
  rw [Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,dotProduct_comm,Matrix.dotProduct_mulVec]

theorem rank_sandwich(u v:ι→ℝ)(M:PMat ι):
    vecMulVec u v*M*vecMulVec u v=(v ⬝ᵥ M*ᵥu)•vecMulVec u v:=by
  rw [Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,Matrix.dotProduct_mulVec]

theorem actual_tilt_trace(T:PMat ι)(y:ι→ℝ)(h:qWarp T y≠0):
    (tiltP T y).trace=(Fintype.card ι:ℝ)-1:=by
  unfold tiltP
  rw [Matrix.trace_sub,Matrix.trace_one,Matrix.trace_smul,Matrix.trace_vecMulVec,
    dotProduct_comm,show y ⬝ᵥ T*ᵥy=qWarp T y from rfl,smul_eq_mul,inv_mul_cancel₀ h]

theorem actual_tilt_idempotent(T:PMat ι)(y:ι→ℝ)(h:qWarp T y≠0):
    tiltP T y*tiltP T y=tiltP T y:=by
  let E:=vecMulVec (T*ᵥy) y
  let a:ℝ:=(qWarp T y)⁻¹
  have HH:E*E=(qWarp T y)•E:=by
    unfold E
    rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
    rfl
  change (1-a•E)*(1-a•E)=1-a•E
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
  rw [HH,smul_smul]
  have A:a*qWarp T y=1:=inv_mul_cancel₀ h
  rw [A,one_smul,sub_self,smul_zero,sub_zero]

def projectedScalar(T X:PMat ι)(y:ι→ℝ):PMat ι:=tiltP T y*(X*T⁻¹)
def relativeWarp(T X:PMat ι)(y:ι→ℝ):ℝ:=qWarp X y/qWarp T y

theorem actual_projected_scalar_trace(T X:PMat ι)(hn:T.det≠0)(y:ι→ℝ):
    (projectedScalar T X y).trace=(X*T⁻¹).trace-relativeWarp T X y:=by
  have W:T⁻¹*ᵥ(T*ᵥy)=y:=by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  unfold projectedScalar tiltP relativeWarp
  rw [Matrix.sub_mul,one_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,rank_trace,
    ←Matrix.mulVec_mulVec,W]
  unfold qWarp
  ring

theorem actual_projected_scalar_square(T X:PMat ι)(hn:T.det≠0)(y:ι→ℝ):
    (projectedScalar T X y*projectedScalar T X y).trace=
      (X*T⁻¹*(X*T⁻¹)).trace-2*qWarp (X*T⁻¹*X) y/qWarp T y+(relativeWarp T X y)^2:=by
  let E:=vecMulVec (T*ᵥy) y
  let R:=X*T⁻¹
  let a:ℝ:=(qWarp T y)⁻¹
  have W:T⁻¹*ᵥ(T*ᵥy)=y:=by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  have EX:(E*R).trace=qWarp X y:=by
    unfold E R qWarp
    rw [rank_trace,←Matrix.mulVec_mulVec,W]
  have E2:(E*R*R).trace=qWarp (X*T⁻¹*X) y:=by
    unfold E R qWarp
    rw [Matrix.mul_assoc (vecMulVec _ _),rank_trace]
    simp_rw [←Matrix.mulVec_mulVec]
    rw [W]
  have RE:(R*(E*R)).trace=qWarp (X*T⁻¹*X) y:=by
    rw [Matrix.trace_mul_comm R, E2]
  have ERER:((E*R)*(E*R)).trace=(qWarp X y)^2:=by
    have H:E*R*E=(qWarp X y)•E:=by
      unfold E R qWarp
      rw [rank_sandwich,←Matrix.mulVec_mulVec,W]
    rw [show (E*R)*(E*R)=E*R*E*R by noncomm_ring,H,Matrix.smul_mul,Matrix.trace_smul,EX,smul_eq_mul,pow_two]
  change (((1-a•E)*R)*((1-a•E)*R)).trace=_
  rw [Matrix.sub_mul,one_mul,Matrix.smul_mul]
  have J:(R-a•(E*R))*(R-a•(E*R))=
      R*R-a•(E*R*R)-a•(R*(E*R))+(a*a)•((E*R)*(E*R)):=by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    abel
  rw [J,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,E2,RE,ERER]
  unfold a R relativeWarp
  simp only [smul_eq_mul]
  ring

def warpedFibreOperator(T X:PMat ι)(y:ι→ℝ):PMat ι:=
    -projectedScalar T X y-(relativeWarp T X y/2)•tiltP T y
theorem actual_projected_left(T X:PMat ι)(y:ι→ℝ)(h:qWarp T y≠0):
    tiltP T y*projectedScalar T X y=projectedScalar T X y:=by
  unfold projectedScalar
  rw [←Matrix.mul_assoc,actual_tilt_idempotent T y h]
theorem actual_warped_fibre_trace(T X:PMat ι)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
    (tr:(T⁻¹*X).trace=0):
    (warpedFibreOperator T X y).trace=(1-((Fintype.card ι:ℝ)-1)/2)*relativeWarp T X y:=by
  unfold warpedFibreOperator
  rw [Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,actual_tilt_trace T y h,
    actual_projected_scalar_trace T X hn y,Matrix.trace_mul_comm X,tr,smul_eq_mul]
  ring

theorem actual_warped_fibre_square(T X:PMat ι)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
    (tr:(T⁻¹*X).trace=0):
    (warpedFibreOperator T X y*warpedFibreOperator T X y).trace=
      (X*T⁻¹*(X*T⁻¹)).trace-2*qWarp (X*T⁻¹*X) y/qWarp T y+
      (((Fintype.card ι:ℝ)-1)/4)*(relativeWarp T X y)^2:=by
  let J:=projectedScalar T X y
  let P:=tiltP T y
  let a:ℝ:=relativeWarp T X y/2
  have LP:P*J=J:=actual_projected_left T X y h
  have PP:P*P=P:=actual_tilt_idempotent T y h
  have jtr:J.trace= -relativeWarp T X y:=by
    unfold J
    rw [actual_projected_scalar_trace T X hn y,Matrix.trace_mul_comm X,tr,zero_sub]
  have O:(-J-a•P)*(-J-a•P)=J*J+a•(J*P)+a•(P*J)+(a*a)•(P*P):=by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul,neg_neg,smul_neg,neg_smul,smul_add]
    module
  change ((-J-a•P)*(-J-a•P)).trace=_
  rw [O,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.trace_smul,PP,Matrix.trace_mul_comm J P,LP,jtr]
  unfold J P a
  rw [actual_projected_scalar_square T X hn y,actual_tilt_trace T y h]
  simp only [smul_eq_mul]
  ring
#print axioms actual_tilt_idempotent
#print axioms actual_projected_scalar_trace
#print axioms actual_projected_scalar_square
#print axioms actual_warped_fibre_trace
#print axioms actual_warped_fibre_square
end AdS5CFT4.Gauge.KKNonAbelian
