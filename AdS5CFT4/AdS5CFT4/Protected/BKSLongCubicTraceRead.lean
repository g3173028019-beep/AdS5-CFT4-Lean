import AdS5CFT4.Protected.BKSLongCenteredTRead
import AdS5CFT4.Protected.BKSLongCenteredRLow
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (trace_br_first)
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncTrace_CX_Y:trace (ncCX N*S 1)=ncK N:=by rw [ncCX_center,ncSeed_traceXY,←ncK_seed]
lemma ncTrace_CY_X:trace (ncCY N*S 0)= -ncK N:=by rw [ncCY_center,ncSeed_traceYX,←ncK_seed]
lemma ncTrace_CX_X:trace (ncCX N*S 0)=0:=by rw [ncCX_center,invCubic,trace_br_first];simp [br]
lemma ncTrace_CY_Y:trace (ncCY N*S 1)=0:=by rw [ncCY_center,invCubic,trace_br_first];simp [br]
lemma ncTrace_CX_zero:trace (ncCX N)=0:=trace_br_zero _ _
lemma ncTrace_CY_zero:trace (ncCY N)=0:=trace_br_zero _ _
lemma ncTrace_C_XXC:trace (ncC N*(S (N:=N) (0:Fin 2)*S 0*ncC N))=ncT4 N:=by
 let X:Mat N (Poly 2 N):=S 0
 have E:=Matrix.trace_mul_cycle' (ncC N) (X*X) (ncC N)
 change trace (ncC N*(X*X*ncC N))=ncT4 N
 simpa only [X,ncT4,Matrix.mul_assoc] using E
lemma ncTrace_C_CXX:trace (ncC N*(ncC N*S (N:=N) (0:Fin 2)*S 0))=ncT4 N:=by simp only [ncT4,Matrix.mul_assoc]
lemma ncTrace_C_XCX:trace (ncC N*(S (N:=N) (0:Fin 2)*ncC N*S 0))=ncS4 N:=by simp only [ncS4,Matrix.mul_assoc]
lemma ncTrace_CX_P:trace (ncCX N*ncPmat N)=2*ncS4 N-ncR N:=by
 have H:br (S (N:=N) (0:Fin 2)) (ncPmat N)=S 0*S 0*ncC N+ncC N*S 0*S 0:=by rw [ncPmat,ncC_center];unfold invComm br;noncomm_ring
 rw [ncCX_center,invCubic,←ncC_center,trace_br_first,H,mul_add,Matrix.trace_add,ncTrace_C_XXC,ncTrace_C_CXX,ncR_trace_read];ring
lemma ncTrace_CY_X3:trace (ncCY N*(S (N:=N) (0:Fin 2)*(S 0*S 0)))=ncR N-3*ncS4 N:=by
 have H:br (S (N:=N) (1:Fin 2)) (S 0*(S 0*S 0))= -(S 0*S 0*ncC N+S 0*ncC N*S 0+ncC N*S 0*S 0):=by rw [ncC_center];unfold invComm br;noncomm_ring
 rw [ncCY_center,invCubic,←ncC_center,trace_br_first,H,Matrix.mul_neg,mul_add,mul_add,Matrix.trace_neg,Matrix.trace_add,Matrix.trace_add,ncTrace_C_XXC,ncTrace_C_XCX,ncTrace_C_CXX,ncR_trace_read];ring
lemma ncQ_T_decomp:ncQmat (S (N:=N) (0:Fin 2)) (ncC N)=ncT N+S 0*ncC N*S 0:=by
 have H:ncT N=br (br (ncC N) (S (N:=N) (0:Fin 2))) (S 0):=by rw [bks_br_center_right,bks_br_center_right];rfl
 rw [H];unfold ncQmat br;noncomm_ring
def ncVTrace(N:ℕ):Mat N (Poly 2 N)→ₗ[ℂ]Poly 2 N where
 toFun M:=trace (ncCX N*ncV 0 M)+trace (ncCY N*ncV 1 M)
 map_add' M B:=by simp only [map_add,mul_add,Matrix.trace_add];ring
 map_smul' c M:=by simp only [map_smul,mul_smul_comm,Matrix.trace_smul,smul_add,RingHom.id_apply]
lemma ncVTrace_T(hN:0<N):ncVTrace N (ncT N)=6*(N:Poly 2 N)*ncR N-8*(N:Poly 2 N)*ncS4 N-8*(ncA N*ncK N):=by
 change trace (ncCX N*ncV 0 (ncT N))+trace (ncCY N*ncV 1 (ncT N))=_
 rw [ncV_T_X hN,ncV_T_Y hN]
 simp only [mul_add,mul_sub,mul_smul_comm,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.mul_one,ncTrace_CX_P,ncTrace_CX_X,ncTrace_CY_Y,ncTrace_CX_Y,ncTrace_CY_X,ncTrace_CX_zero,ncTrace_CY_zero,ncTrace_CY_X3,ncR,mul_zero];ring
lemma ncVTrace_XCX(hN:0<N):ncVTrace N (S (N:=N) (0:Fin 2)*ncC N*S 0)= -(N:Poly 2 N)*ncR N+2*(ncA N*ncK N):=by
 change trace (ncCX N*ncV 0 (S 0*ncC N*S 0))+trace (ncCY N*ncV 1 (S 0*ncC N*S 0))=_
 rw [ncV_XCX_X hN,ncV_XCX_Y hN]
 simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,ncTrace_CX_X,ncTrace_CY_X,ncR,mul_zero];ring
lemma ncVTrace_Q(hN:0<N):ncVTrace N (ncQmat (S (N:=N) (0:Fin 2)) (ncC N))=5*(N:Poly 2 N)*ncR N-8*(N:Poly 2 N)*ncS4 N-6*(ncA N*ncK N):=by rw [ncQ_T_decomp,map_add,ncVTrace_T hN,ncVTrace_XCX hN];ring
lemma ncVTrace_AC(hN:0<N):ncVTrace N (ncA N•ncC N)= -4*(N:Poly 2 N)*(ncA N*ncK N)+2*ncR N:=by
 change trace (ncCX N*ncV 0 (ncA N•ncC N))+trace (ncCY N*ncV 1 (ncA N•ncC N))=_
 rw [ncV_ACX hN,ncV_ACY hN]
 simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,MvPolynomial.smul_eq_C_mul,map_ofNat,ncTrace_CX_Y,ncTrace_CY_X,ncR];ring
#print axioms ncVTrace_T
#print axioms ncVTrace_Q
#print axioms ncVTrace_AC
end AdS5CFT4.Protected.TwoLoopBPS
