import AdS5CFT4.Gauge.KKNonlinearTFibreTrace
/-! Exact readout of the trace and tracefree deformation in an
actual tangent hyperplane metric. No ambient zero modes are
mistaken for tangent physical polarizations: the rectangular
frame and Schur-complement inverse give the actual endomorphism.
No entire warped Einstein kinetic action claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators Matrix
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]

def fibreDerivativeForm(T X:PMat ι)(y:ι→ℝ):PMat ι:=
    -(T⁻¹*X*T⁻¹)-(relativeWarp T X y/2)•T⁻¹

def tangentDeformation(T X:PMat ι)(y:ι→ℝ)(V:Matrix ι κ ℝ):PMat κ:=
    (Vᵀ*T⁻¹*V)⁻¹*(Vᵀ*fibreDerivativeForm T X y*V)

theorem actual_Q_form(T X:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ):
    tangentQ T y*fibreDerivativeForm T X y=warpedFibreOperator T X y:=by
  unfold fibreDerivativeForm warpedFibreOperator projectedScalar
  rw [Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_smul]
  have J:tangentQ T y*(T⁻¹*X*T⁻¹)=tangentQ T y*T⁻¹*(X*T⁻¹):=by simp only [Matrix.mul_assoc]
  rw [J,actual_tangentQ_times_inverse T hs hn y]

theorem actual_Q_restricted(T:PMat ι)(hs:Tᵀ=T)(y:ι→ℝ)(h:qWarp T y≠0)
    (V:Matrix ι κ ℝ)(proj:V*Vᵀ=1-vecMulVec y y):
    tangentQ T y*(V*Vᵀ)=tangentQ T y ∧ (V*Vᵀ)*tangentQ T y=tangentQ T y:=by
  let Q:=tangentQ T y
  have Qy:Q*ᵥy=0:=actual_Q_normal_zero T y h
  have Qs:Qᵀ=Q:=actual_Q_symmetric T hs y
  have yQ:y ᵥ*Q=0:=by rw [←Qs,Matrix.vecMul_transpose,Qy]
  have U:(vecMulVec y y)*Q=0:=by rw [Matrix.vecMulVec_mul,yQ,Matrix.vecMulVec_zero]
  have W:Q*(vecMulVec y y)=0:=by rw [Matrix.mul_vecMulVec,Qy,Matrix.zero_vecMulVec]
  change Q*(V*Vᵀ)=Q ∧ (V*Vᵀ)*Q=Q
  constructor
  · rw [proj,Matrix.mul_sub,mul_one,W,sub_zero]
  · rw [proj,Matrix.sub_mul,one_mul,U,sub_zero]

theorem actual_deformation_pullback(T X:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
    (V:Matrix ι κ ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0):
    tangentDeformation T X y V=Vᵀ*warpedFibreOperator T X y*V:=by
  unfold tangentDeformation
  rw [actual_tangent_frame_inverse T hs hn y h V ortho proj tan]
  let Q:=tangentQ T y
  let U:=fibreDerivativeForm T X y
  have R:Q*(V*Vᵀ)=Q:=(actual_Q_restricted T hs y h V proj).1
  calc _=Vᵀ*(Q*(V*Vᵀ))*U*V :=by simp only [Matrix.mul_assoc]; rfl
       _=_:=by rw [R,Matrix.mul_assoc Vᵀ Q U,actual_Q_form T X hs hn y]

theorem actual_tangent_trace_pair(T X:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
    (V:Matrix ι κ ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0):
    (tangentDeformation T X y V).trace=(warpedFibreOperator T X y).trace ∧
      (tangentDeformation T X y V*tangentDeformation T X y V).trace=
        (warpedFibreOperator T X y*warpedFibreOperator T X y).trace:=by
  let B:=warpedFibreOperator T X y
  have E:tangentDeformation T X y V=Vᵀ*B*V:=actual_deformation_pullback T X hs hn y h V ortho proj tan
  have Q:=(actual_Q_restricted T hs y h V proj).2
  have L:(V*Vᵀ)*B=B:=by
    unfold B
    rw [←actual_Q_form T X hs hn y,←Matrix.mul_assoc,Q]
  have Tr(F:PMat ι)(l:(V*Vᵀ)*F=F):(Vᵀ*F*V).trace=F.trace:=by
    rw [Matrix.trace_mul_comm (Vᵀ*F) V,←Matrix.mul_assoc,l]
  refine ⟨?_,?_⟩
  · rw [E,Tr B L]
  · rw [E,show (Vᵀ*B*V)*(Vᵀ*B*V)=Vᵀ*B*((V*Vᵀ)*B)*V by simp only [Matrix.mul_assoc],L,
      Matrix.mul_assoc Vᵀ B B,Tr (B*B) (by rw [←Matrix.mul_assoc,L])]

def tracefreeEndo(M:PMat κ):PMat κ:=M-(M.trace/(Fintype.card κ:ℝ))•1
theorem actual_tracefree_square(M:PMat κ)(h:(Fintype.card κ:ℝ)≠0):
    (tracefreeEndo M*tracefreeEndo M).trace=(M*M).trace-M.trace^2/(Fintype.card κ:ℝ):=by
  unfold tracefreeEndo
  let a:ℝ:=M.trace/(Fintype.card κ:ℝ)
  change ((M-a•1)*(M-a•1)).trace=_
  have E:(M-a•1)*(M-a•1)=M*M-(2*a)•M+(a*a)•1:=by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,one_mul,one_mul]
    module
  rw [E,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one]
  unfold a
  simp only [smul_eq_mul]
  field_simp [h]
  <;>ring

theorem actual_five_fibre_kinetic(T X:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
    (V:Matrix ι κ ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0)
    (n:Fintype.card ι=6)(k:Fintype.card κ=5)(tr:(T⁻¹*X).trace=0):
    let B:=tangentDeformation T X y V
    B.trace=-(3/2)*relativeWarp T X y ∧
    (tracefreeEndo B*tracefreeEndo B).trace=
      (X*T⁻¹*(X*T⁻¹)).trace-2*qWarp (X*T⁻¹*X) y/qWarp T y+
      (4/5)*(relativeWarp T X y)^2:=by
  dsimp
  have A:=actual_tangent_trace_pair T X hs hn y h V ortho proj tan
  have D:=actual_warped_fibre_trace T X hn y h tr
  have S:=actual_warped_fibre_square T X hn y h tr
  rw [n] at D S
  have E:(tangentDeformation T X y V).trace=-(3/2)*relativeWarp T X y:=by
    rw [A.1,D]
    push_cast
    ring
  refine ⟨E,?_⟩
  rw [actual_tracefree_square _ (by rw [k];norm_num),A.2,S,E,k]
  push_cast
  ring
#print axioms actual_deformation_pullback
#print axioms actual_tangent_trace_pair
#print axioms actual_five_fibre_kinetic
end AdS5CFT4.Gauge.KKNonAbelian
