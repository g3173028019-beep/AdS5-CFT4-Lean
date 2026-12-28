import AdS5CFT4.Protected.NonextremalOneBridgeMerge
import AdS5CFT4.Protected.TracelessRadical

/-! The actual traceless complex Gaussian linear bridge, in the original
N²-entry measure with orthogonal center subtraction. The negative term
is precisely the trace projector, not a formal change in color counting. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MeasureTheory
open scoped ComplexConjugate

lemma trace_centered_left{N:ℕ}(X A:Mat N):
 Matrix.trace (tracelessPart X*A)=Matrix.trace (X*A)-Matrix.trace X*Matrix.trace A/(N:ℂ):=by
 simp [tracelessPart,Matrix.sub_mul,smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,div_eq_mul_inv]
 ring
lemma trace_centered_right{N:ℕ}(X A:Mat N):
 Matrix.trace (X*tracelessPart A)=Matrix.trace (X*A)-Matrix.trace X*Matrix.trace A/(N:ℂ):=by
 rw [Matrix.trace_mul_comm,trace_centered_left,Matrix.trace_mul_comm X A]
 ring
lemma trace_move_center{N:ℕ}(X A:Mat N):
 Matrix.trace (tracelessPart X*A)=Matrix.trace (X*tracelessPart A):=by rw [trace_centered_left,trace_centered_right]
lemma trace_projector_pair{N:ℕ}(hn:0<N)(A B:Mat N):
 Matrix.trace (tracelessPart A*tracelessPart B)=Matrix.trace (A*B)-Matrix.trace A*Matrix.trace B/(N:ℂ):=by
 rw [trace_centered_left,trace_centered_right,tracelessPart_trace hn.ne']
 simp
lemma adjoint_center{N:ℕ}(X:Mat N):(tracelessPart X)ᴴ=tracelessPart Xᴴ:=by
 unfold tracelessPart
 rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.trace_conjTranspose,star_div₀]
 simp only [star_natCast]

theorem centered_bridge_L1{N:ℕ}(A B:Mat N):
 Integrable (fun z:Edge N→ℂ=>Matrix.trace (tracelessPart (readMatrix N z)*A)*Matrix.trace ((tracelessPart (readMatrix N z))ᴴ*B))
 (Gaussian.ensemble (Edge N)):=by
 have H:=actual_bridge_L1 (tracelessPart A) (tracelessPart B)
 apply H.congr
 filter_upwards [] with z
 rw [adjoint_center,trace_move_center,trace_move_center]

theorem actual_centered_bridge{N:ℕ}(hn:0<N)(A B:Mat N):
 (∫z:Edge N→ℂ,Matrix.trace (tracelessPart (readMatrix N z)*A)*Matrix.trace ((tracelessPart (readMatrix N z))ᴴ*B) ∂Gaussian.ensemble (Edge N))=
 Matrix.trace (A*B)-Matrix.trace A*Matrix.trace B/(N:ℂ):=by
 simp_rw [adjoint_center,trace_move_center]
 rw [actual_bridge,trace_projector_pair hn]

#print axioms centered_bridge_L1
#print axioms actual_centered_bridge
end AdS5CFT4.Protected.OneBridge
