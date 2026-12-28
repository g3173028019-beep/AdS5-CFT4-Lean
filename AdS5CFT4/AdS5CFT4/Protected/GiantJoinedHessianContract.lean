import AdS5CFT4.Protected.GiantJoinedGradientScaled
/-! Actual finite-color sums of the two oppositely oriented mixed
Hessian contractions. The N and trace terms are original matrix-unit
closures, not planar or large-rank approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical

lemma forward_scaled_sum{N:ℕ}(i k:Fin N):
 (∑j:Fin N,giant N*part true j k (grad false (joined N) i j))=
 (openJoined N*adj N) i k-adj N i k*(adj N*Xmat N*Zmat N).trace-
 (Zmat N*Xmat N*adj N) i k*(adj N).trace+
 giant N*((N:P N)*(adj N*Xmat N) i k+(1:GM N) i k*(Xmat N*adj N).trace):=by
 simp_rw [scaled_joined_entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 have F:(∑j:Fin N,adj N j k*openJoined N i j)=(openJoined N*adj N) i k:=by
    simp [Matrix.mul_apply,mul_comm]
 rw [F]
 simp only [←Finset.mul_sum,Matrix.trace,Matrix.diag,Matrix.one_apply,ite_true,mul_one,
   Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma backward_scaled_sum{N:ℕ}(i k:Fin N):
 (∑j:Fin N,giant N*part true i j (grad false (joined N) j k))=
 (adj N*openJoined N) i k-(adj N).trace*(adj N*Xmat N*Zmat N) i k-
 (Zmat N*Xmat N*adj N).trace*adj N i k+
 giant N*((adj N*Xmat N).trace*(1:GM N) i k+(N:P N)*(Xmat N*adj N) i k):=by
 simp_rw [scaled_joined_entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   ←Finset.mul_sum,←Finset.sum_mul]
 simp only [←Finset.mul_sum,←Finset.sum_mul,←Matrix.mul_apply,
   Matrix.trace,Matrix.diag,Matrix.one_apply,ite_true,one_mul,
   Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma open_trace_left(N:ℕ):(adj N*Xmat N*Zmat N).trace=giant N*(Xmat N).trace:=by
 rw [Matrix.trace_mul_comm (adj N*Xmat N) (Zmat N),←Matrix.mul_assoc]
 have H:Zmat N*adj N=giant N•(1:GM N):=Matrix.mul_adjugate _
 rw [H]
 simp [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
lemma open_trace_right(N:ℕ):(Zmat N*Xmat N*adj N).trace=giant N*(Xmat N).trace:=by
 rw [Matrix.trace_mul_comm (Zmat N*Xmat N) (adj N),←Matrix.mul_assoc]
 have H:adj N*Zmat N=giant N•(1:GM N):=Matrix.adjugate_mul _
 rw [H]
 simp [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

theorem actual_hessian_contract(N:ℕ):
 giant N•derivativeComm (joined N)=
 comm (openJoined N) (adj N)+(adj N).trace•(adj N*Xmat N*Zmat N-Zmat N*Xmat N*adj N)+
 (giant N*(N:P N))•comm (adj N) (Xmat N):=by
 apply Matrix.ext
 intro i k
 change giant N*(∑j:Fin N,(part false i j (part true j k (joined N))-part true i j (part false j k (joined N))))=_
 have E(j:Fin N):part false i j (part true j k (joined N))=
    part true j k (grad false (joined N) i j):=pderiv_comm _ _ _
 have F(j:Fin N):part false j k (joined N)=grad false (joined N) j k:=rfl
 simp only [E,F,
    mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
 rw [forward_scaled_sum,backward_scaled_sum,open_trace_left,open_trace_right,
    Matrix.trace_mul_comm (Xmat N) (adj N)]
 simp only [Perturbative.comm,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 ring

#print axioms forward_scaled_sum
#print axioms backward_scaled_sum
#print axioms actual_hessian_contract
end AdS5CFT4.Protected.GiantLoop
