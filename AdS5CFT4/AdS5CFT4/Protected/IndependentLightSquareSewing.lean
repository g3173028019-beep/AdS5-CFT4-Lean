import AdS5CFT4.Protected.IndependentLightSquarePacket
/-! The identity component of the X² covariance is removed
by the true color commutator, not by a large-N limit. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian
open scoped Classical ComplexConjugate
variable {n:ℕ}
def commCoeff(A:M n)(i j:Fin n):ColorFunc n:=fun e=>L A i j e-R A i j e
def squareComm(A:M n)(x:ColorFunc n):M n:=A*(light x*light x)-(light x*light x)*A
lemma diag_zero(A:M n)(i j:Fin n):
 (∑a:Fin n,commCoeff A i j (a,a))=0:=by
 simp [commCoeff,L,R,sum_sub_distrib]

lemma conjugate_diag_zero(A:M n)(i j:Fin n):
 (∑a:Fin n,conj (commCoeff A i j (a,a)))=0:=by
 rw [←map_sum,diag_zero,map_zero]

lemma square_comm_eval(A:M n)(i j:Fin n)(x:ColorFunc n):
 squarePacket (commCoeff A i j) x=squareComm A x i j:=by
 unfold squarePacket commCoeff squareComm
 rw [packet_sub,left_eval,right_eval]
 rfl
lemma linear_comm_eval(A:M n)(i j:Fin n)(x:ColorFunc n):
 packet (commCoeff A i j) x=entry A i j x:=by
 unfold commCoeff entry
 rw [packet_sub,left_eval,right_eval,Matrix.sub_apply]

theorem actual_square_entry(A:M n)(i j:Fin n):
 Integrable (fun x=>conj (squareComm A x i j)*squareComm A x i j) (ensemble (Fin n×Fin n)) ∧
 (∫x,conj (squareComm A x i j)*squareComm A x i j ∂ensemble (Fin n×Fin n))=
 (n:ℂ)*(∫x,conj (entry A i j x)*entry A i j x ∂ensemble (Fin n×Fin n)):=by
 have T:=actual_square_packet (commCoeff A i j) (commCoeff A i j)
 have V:=actual_packet_pair (commCoeff A i j) (commCoeff A i j)
 simp_rw [linear_comm_eval] at V
 simp_rw [square_comm_eval,diag_zero,mul_zero,add_zero,←V.2] at T
 exact T

theorem actual_square_sewing(A:M n):
 Integrable (fun x=>normSq (squareComm A x)) (ensemble (Fin n×Fin n)) ∧
 (∫x,normSq (squareComm A x) ∂ensemble (Fin n×Fin n))=
 (n:ℂ)*(2*(n:ℂ)*normSq A-2*conj (tr A)*tr A):=by
 have I(i j:Fin n):=(actual_square_entry A i j).1
 have O(i j:Fin n):=(actual_entry A i j).1
 unfold normSq
 refine ⟨integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j)),?_⟩
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
 simp_rw [integral_finsetSum _ (fun j _=>I _ j),(actual_square_entry _ _ _).2,←mul_sum]
 have H: (∑i,∑j,∫x,conj (entry A i j x)*entry A i j x ∂ensemble (Fin n×Fin n))=
   ∫x,normSq (A*light x-light x*A) ∂ensemble (Fin n×Fin n):=by
   have E(x:ColorFunc n):normSq (A*light x-light x*A)=
       ∑i,∑j,conj (entry A i j x)*entry A i j x:=rfl
   simp_rw [E]
   rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>O i j))]
   simp_rw [integral_finsetSum _ (fun j _=>O _ j)]
 rw [H,(actual_color_sewing A).2]
 rfl

#print axioms actual_square_sewing
end AdS5CFT4.Protected.IndependentLight
