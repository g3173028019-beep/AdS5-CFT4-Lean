import AdS5CFT4.Protected.GiantDeterminantGradient
/-! Actual nonplanar D2 join between maximal determinant and a
two-letter trace. The two factors separately have zero D2, but
their product sources a determinant-marked word of the same charges. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical
def pairTrace(N:ℕ):P N:=obs [false,false]
def joined(N:ℕ):P N:=((Zmat N*Xmat N)*(Zmat N).adjugate*Xmat N).trace
def pairState(N:ℕ):P N:=giant N*pairTrace N

lemma pair_trace(N:ℕ):pairTrace N=(Xmat N*Xmat N).trace:=by
 simp [pairTrace,obs,word,Xmat]

lemma pair_grad_X(N:ℕ):grad false (pairTrace N)=Xmat N+Xmat N:=by
 rw [pairTrace,grad_obs]
 simp [cuts,word,Xmat]
lemma pair_grad_Z(N:ℕ):grad true (pairTrace N)=0:=by
 rw [pairTrace,grad_obs]
 simp [cuts]
lemma pair_protected(N:ℕ):oneLoop (pairTrace N)=0:=by
 rw [pairTrace,oneLoop_channels]
 simp [channel,cuts]

theorem actual_join_comm(N:ℕ):
 oneLoop (pairState N)=
 -((Perturbative.comm (Xmat N) (Zmat N))*Perturbative.comm (Xmat N+Xmat N) (Zmat N).adjugate).trace:=by
 rw [pairState,oneLoop_product,giant_protected,pair_protected,true_gradient,false_gradient,
     pair_grad_Z,pair_grad_X]
 simp [Perturbative.comm,Xmat,Zmat]

lemma trace_expand {ι R:Type*}[Fintype ι][DecidableEq ι][CommRing R]
 (Z X A:Matrix ι ι R)(d:R)(H:Z*A=d•(1:Matrix ι ι R))(K:A*Z=d•(1:Matrix ι ι R)):
 (Perturbative.comm X Z*Perturbative.comm (X+X) A).trace=
  4*((Z*X*A*X).trace-d*(X*X).trace):=by
 have V:(X*Z*X*A).trace=(Z*X*A*X).trace:=by
  rw [show X*Z*X*A = X*(Z*X*A) by noncomm_ring, Matrix.trace_mul_comm]
 have U:(Z*X*X*A).trace=d*(X*X).trace:=by
  rw [Matrix.trace_mul_comm (Z*X*X) A,←Matrix.mul_assoc,←Matrix.mul_assoc,K]
  simp [Matrix.smul_mul,Matrix.trace_smul]
 have W:(X*Z*A*X).trace=d*(X*X).trace:=by
  rw [Matrix.mul_assoc X Z A,H]
  simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]
 have C:(Z*X*A*X).trace=(Z*X*A*X).trace:=rfl
 simp only [Perturbative.comm,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub]
 simp only [←Matrix.mul_assoc,V,U,W]
 ring

theorem actual_giant_pair_join(N:ℕ):
 oneLoop (pairState N)=4*(pairState N-joined N):=by
 rw [actual_join_comm,trace_expand _ _ _ (giant N) (Matrix.mul_adjugate _) (Matrix.adjugate_mul _)]
 rw [pairState,pair_trace,joined]
 ring

/-- The linear trace has only the identity gradient, so it does not join. -/
theorem linear_trace_no_join(N:ℕ):
 oneLoop (giant N*obs [false])=0:=by
 rw [oneLoop_product,giant_protected,true_gradient,false_gradient,grad_obs,grad_obs,oneLoop_channels]
 simp [channel,cuts,word,Perturbative.comm]

#print axioms actual_giant_pair_join
#print axioms linear_trace_no_join
end AdS5CFT4.Protected.GiantLoop
