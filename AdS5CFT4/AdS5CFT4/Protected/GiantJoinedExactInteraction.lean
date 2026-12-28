import AdS5CFT4.Protected.GiantJoinedHessianContract
import AdS5CFT4.Protected.GiantJoinedTraceContractions
/-! Complete actual H-action on the second determinant-marked word.
The new spectator-sensitive polynomial is literal trace of the
original adjugate directional derivative, not division by det Z.
No two-state closure is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical
def traceAdjDerivative(N:ℕ):GM N:=∑i:Fin N,mpart true i i (adj N)
def spectatorJoined(N:ℕ):P N:=
 (Zmat N*Zmat N*Xmat N*traceAdjDerivative N*Xmat N).trace-
 (adj N).trace*(Zmat N*Xmat N*Xmat N).trace

lemma inserted_diag_sum(N:ℕ):(∑i:Fin N,inserted i i)= (1:GM N):=by
 apply Matrix.ext
 intro i j
 by_cases H:i=j
 · subst j;simp [inserted,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply]
 · have J(x:Fin N):¬(x=i∧x=j):=fun E=>H (E.1.symm.trans E.2)
   simp [inserted,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,H,J]

theorem scaled_traceAdj(N:ℕ):
 giant N•traceAdjDerivative N=(adj N).trace•adj N-adj N*adj N:=by
 rw [traceAdjDerivative,Finset.smul_sum]
 simp_rw [adj_scaled_derivative,Finset.sum_sub_distrib,←Finset.sum_smul,
   ←Matrix.sum_mul,←Matrix.mul_sum,inserted_diag_sum,mul_one]
 rfl

lemma scaled_spectator(N:ℕ):
 giant N*spectatorJoined N=
 (adj N).trace*(Zmat N*Zmat N*Xmat N*adj N*Xmat N).trace-
 (Zmat N*Zmat N*Xmat N*adj N*adj N*Xmat N).trace-
 giant N*(adj N).trace*(Zmat N*Xmat N*Xmat N).trace:=by
 have E:giant N*(Zmat N*Zmat N*Xmat N*traceAdjDerivative N*Xmat N).trace=
   (Zmat N*Zmat N*Xmat N*(giant N•traceAdjDerivative N)*Xmat N).trace:=by
    simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
 rw [spectatorJoined,mul_sub,E,scaled_traceAdj]
 simp only [mul_sub,sub_mul,Matrix.trace_sub,Matrix.mul_smul,Matrix.smul_mul,
   Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
 ring

theorem actual_second_giant_source(N:ℕ):
 oneLoop (joined N)=2*(((N:P N)+2)*joined N-((N:P N)+1)*pairState N+spectatorJoined N):=by
 have H:Zmat N*adj N=giant N•(1:GM N):=Matrix.mul_adjugate _
 have K:adj N*Zmat N=giant N•(1:GM N):=Matrix.adjugate_mul _
 have E:giant N*oneLoop (joined N)=
   -(comm (Xmat N) (Zmat N)*(giant N•derivativeComm (joined N))).trace:=by
   simp [oneLoop,Xmat,Zmat,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
 rw [actual_hessian_contract,openJoined] at E
 simp only [mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
   trace_full_open_comm _ _ _ (giant N) H K,
   trace_arc_join _ _ _ (giant N) H K,
   trace_first_join _ _ _ (giant N) H K] at E
 have S:=scaled_spectator N
 apply mul_left_cancel₀ (giant_nonzero N)
 rw [E]
 change _=giant N*(2*(((N:P N)+2)*(Zmat N*Xmat N*adj N*Xmat N).trace-
   ((N:P N)+1)*(giant N*pairTrace N)+spectatorJoined N))
 rw [pair_trace]
 linear_combination -2*S

#print axioms scaled_traceAdj
#print axioms actual_second_giant_source
end AdS5CFT4.Protected.GiantLoop
