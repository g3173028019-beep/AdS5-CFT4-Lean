import AdS5CFT4.Protected.TracelessFlavorTrace

/-! The actual one-matrix center-removal map is a self-adjoint
idempotent in the measured holomorphic Bargmann Gram at positive
rank. Thus all centered moments can be evaluated with just one
centered polynomial leg. This uses the literal finite-rank
trace projector, not a planar U/SU rescaling. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows creation measured_lift_adjoint lift_X)
open scoped Classical ComplexConjugate

def centerRows(N:ℕ)(e f:Edge N):ℂ:=
 (if f=e then 1 else 0)-(if e.1=e.2 ∧ f.1=f.2 then (N:ℂ)⁻¹ else 0)

lemma center_sum_rows(N:ℕ)(e:Edge N):lift (centerRows N) (X e)=Traceless.project N (X e):=by
 rw [lift_X,creation,Traceless.project,aeval_X]
 have S(f:Edge N):C (centerRows N e f)*(X f:P N)=(if f=e then X f else 0)-
  (if e.1=e.2 ∧ f.1=f.2 then C ((N:ℂ)⁻¹)*X f else 0):=by
   by_cases h:f=e
   · subst f;by_cases H:e.1=e.2 <;>simp [centerRows,H,sub_mul]
   · by_cases H:e.1=e.2 ∧ f.1=f.2 <;>simp [centerRows,h,H,sub_mul]
 simp_rw [S,sum_sub_distrib]
 have H:(∑f:Edge N,if f=e then (X f:P N) else 0)=X e:=by simp
 rw [H]
 by_cases he:e.1=e.2
 · simp only [he,true_and,if_pos]
   rw [Fintype.sum_prod_type]
   have J(i:Fin N):(∑j:Fin N,if i=j then C ((N:ℂ)⁻¹)*X (i,j) else 0)=C ((N:ℂ)⁻¹)*X (i,i):=by
     rw [sum_eq_single i]
     · simp
     · intro j hj hne;simp [Ne.symm hne]
     · simp
   simp_rw [J,Traceless.traceCoord,mul_sum]
 · simp [he]
lemma lift_center(N:ℕ):lift (centerRows N)=Traceless.project N:=by
 apply MvPolynomial.algHom_ext;intro e;exact center_sum_rows N e
lemma adjoint_center_rows(N:ℕ):adjointRows (centerRows N)=centerRows N:=by
 funext e f
 by_cases h:e=f
 · subst f;by_cases he:e.1=e.2 <;>simp [adjointRows,centerRows,he]
 · by_cases he:e.1=e.2 <;> by_cases hf:f.1=f.2 <;>simp [adjointRows,centerRows,h,Ne.symm h,he,hf]

theorem centered_self_adjoint(N:ℕ)(p q:P N):
 Gaussian.inner (Traceless.project N p) q=Gaussian.inner p (Traceless.project N q):=by
 rw [←lift_center,measured_lift_adjoint,adjoint_center_rows]

theorem centered_idempotent{N:ℕ}(hN:0<N)(p:P N):Traceless.project N (Traceless.project N p)=Traceless.project N p:=by
 apply MvPolynomial.funext;intro z
 have E:AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.readMatrix (readMatrix N z)=z:=by funext e;rcases e with ⟨a,b⟩;rfl
 rw [←E,Traceless.eval_project,Traceless.eval_project,Traceless.eval_project]
 rw [show tracelessPart (tracelessPart (readMatrix N z))=tracelessPart (readMatrix N z) by
  nth_rw 1 [tracelessPart];simp [tracelessPart_trace hN.ne']]

theorem centered_pair{N:ℕ}(hN:0<N)(p q:P N):
 Gaussian.inner (Traceless.project N p) (Traceless.project N q)=Gaussian.inner p (Traceless.project N q):=by
 rw [centered_self_adjoint,centered_idempotent hN]

#print axioms centered_self_adjoint
#print axioms centered_pair
end AdS5CFT4.Protected.OneBridge
