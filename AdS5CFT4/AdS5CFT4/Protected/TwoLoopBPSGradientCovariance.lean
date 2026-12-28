import AdS5CFT4.Protected.InvariantGradientCrossCoefficient
import AdS5CFT4.Protected.ProtectedGaussianEuler
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected.OneBridge (tTrace homogeneous_tTrace ground_tTrace eval_tTrace)
open AdS5CFT4.Protected.SingleParticle (invariantU)
open AdS5CFT4.Protected.TraceSplit (P)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (readMatrix)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma centered_similarity(A U V:Matrix (Fin N) (Fin N) ℂ)(h:U*V=1)(h':V*U=1):
 tracelessPart (U*A*V)=U*tracelessPart A*V:=by
 have tr:(U*A*V).trace=A.trace:=by rw [Matrix.trace_mul_cycle,h',one_mul]
 simp [tracelessPart,tr,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,h]
lemma trace_similarity_power(A U V:Matrix (Fin N) (Fin N) ℂ)(h:U*V=1)(h':V*U=1)(k:ℕ):
 trace ((U*A*V)^k)=trace (A^k):=by
 have P (j:ℕ):(U*A*V)^j=U*A^j*V:=by
   induction j with
   |zero=>simp [h]
   |succ j ih=>
     rw [pow_succ,ih,pow_succ]
     calc
       _= U*A^j*(V*U)*A*V:=by simp only [Matrix.mul_assoc]
       _=_:=by rw [h'];simp [Matrix.mul_assoc]
 rw [P,Matrix.trace_mul_cycle,h',one_mul]
lemma centered_trace_invariant(N k:ℕ):invariantU (tTrace N k):=by
 intro U hu hv A
 rw [eval_tTrace,eval_tTrace]
 have H (B:Matrix (Fin N) (Fin N) ℂ):AdS5CFT4.Protected.OneBridge.readMatrix N (readMatrix B)=B:=by ext i j;rfl
 rw [H,H,centered_similarity A U Uᴴ hu hv]
 exact trace_similarity_power (tracelessPart A) U Uᴴ hu hv k
theorem measured_tTrace_gradient (hN:2≤N)(k:ℕ)(i j:Fin N×Fin N):
 Gaussian.inner (pderiv i (tTrace N k)) (pderiv j (tTrace N k))=
 ((k:ℂ)*Gaussian.inner (tTrace N k) (tTrace N k)/((N:ℂ)^2-1))*InvariantGradient.proj i j:=by
 exact InvariantGradient.physical_proj hN _ _ (homogeneous_tTrace N k) (homogeneous_tTrace N k) (centered_trace_invariant N k) (centered_trace_invariant N k) (ground_tTrace N k) i j
#print axioms centered_trace_invariant
#print axioms measured_tTrace_gradient
end AdS5CFT4.Protected.TwoLoopBPS
