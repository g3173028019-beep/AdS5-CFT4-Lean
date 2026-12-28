import AdS5CFT4.SUSY.TensorTorusSupertranslation
import AdS5CFT4.Localization.TensorTorusKK
/-! Actual torus orthonormal momenta for the previously
verified period-one T² geometry, now read by the 6d chiral
supertranslation algebra. We reuse the real localization
lane's mass eigenvalue and its proven uniform nonzero gap.
The independent result is the physical central charge
η=p_4+i p_5 from the same actual orthonormal momentum
covector, not a new assumed complex parameter. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.TensorSpin
open AdS5CFT4.Localization.TensorTorus

def frameScale(y A:ℝ):ℝ:=Real.sqrt (A/y)
def torusU(y A:ℝ)(q:Cycle):ℝ:=2*π*(q.1:ℝ)/frameScale y A
def torusV(x y A:ℝ)(q:Cycle):ℝ:=2*π*((q.2:ℝ)-x*(q.1:ℝ))/(y*frameScale y A)
def torusFrame(x y A:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![frameScale y A,frameScale y A*x;0,frameScale y A*y]
theorem actual_frame_metric(x y A:ℝ)(Y:0<y)(H:0<A):
 (torusFrame x y A)ᵀ*torusFrame x y A=torusMetric x y A:=by
 have K:frameScale y A^2=A/y:=Real.sq_sqrt (div_nonneg H.le Y.le)
 ext i j
 fin_cases i <;>fin_cases j <;>simp [torusFrame,torusMetric,Matrix.mul_apply,Fin.sum_univ_two] <;>
  ring_nf <;> rw [K] <;> field_simp [Y.ne'] <;> ring
theorem actual_covector(x y A:ℝ)(Y:0<y)(H:0<A)(q:Cycle):
 (torusFrame x y A)ᵀ *ᵥ ![torusU y A q,torusV x y A q]=momenta q:=by
 have S:frameScale y A≠0:=(Real.sqrt_pos.2 (div_pos H Y)).ne'
 ext i;fin_cases i <;>
 simp [torusFrame,torusU,torusV,momenta,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
 field_simp [Y.ne',S] <;>ring
def kkMomentum(p:FourMomentum)(x y A:ℝ)(q:Cycle):Momentum6:=
 ⟨p,torusU y A q,torusV x y A q⟩
theorem actual_KK_central_norm(p:FourMomentum)(x y A:ℝ)(Y:0<y)(H:0<A)(q:Cycle):
 Complex.normSq (eta (kkMomentum p x y A q))=kkMassSq x y A q:=by
 rw [actual_central_norm]
 have K:frameScale y A^2=A/y:=Real.sq_sqrt (div_nonneg H.le Y.le)
 simp [kkMomentum,torusU,torusV,kkMassSq,div_pow,K,mul_pow]
 field_simp [Y.ne',H.ne'];ring
theorem actual_massless_6d_charge(p:FourMomentum)(x y A:ℝ)(Y:0<y)(H:0<A)(q:Cycle)
 (N:sq6 (kkMomentum p x y A q)=0):
 p.square= -kkMassSq x y A q:=by
 have E:=actual_null_central_mass _ N
 rw [actual_KK_central_norm p x y A Y H] at E
 exact E
theorem actual_nonzero_quantized_central(p:FourMomentum)(x y A:ℝ)(Y:0<y)(H:0<A)(q:Cycle)(hq:q≠(0,0)):
 (2*π)^2*min 1 (y^2)/(A*y)≤Complex.normSq (eta (kkMomentum p x y A q)):=by
 rw [actual_KK_central_norm p x y A Y H]
 exact KK_gap x y A Y H q hq
theorem actual_KK_zero_mode(p:FourMomentum)(x y A:ℝ)(a b:Fin 2)(i j:Fin 4):
 qq (kkMomentum p x y A (0,0)) a b i j=0 ∧
 qBarqBar (kkMomentum p x y A (0,0)) a b i j=0 ∧
 qqBar (kkMomentum p x y A (0,0)) a b i j=(if i=j then pauli p a b else 0):=by
 apply actual_zero_mode <;>simp [kkMomentum,torusU,torusV]
#print axioms actual_covector
#print axioms actual_KK_central_norm
#print axioms actual_massless_6d_charge
#print axioms actual_nonzero_quantized_central
#print axioms actual_KK_zero_mode
end AdS5CFT4.SUSY.TensorSpin
