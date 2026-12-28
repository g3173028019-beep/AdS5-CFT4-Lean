import AdS5CFT4.Protected.BKSLongRawRLow
import AdS5CFT4.Protected.BKSLongRankThreeTrace
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def ncQmat{R:Type*}[CommRing R](X C:Mat N R):Mat N R:=X*X*C+C*X*X-X*C*X
lemma ncRingQ_words{R:Type*}[Ring R](x y:R):ncQW (ncRingWord x y)=x*x*ncRingBr x y+ncRingBr x y*x*x-x*ncRingBr x y*x:=by
 simp only [ncQW,ncRingWord,ncRingBr,if_true,if_neg (show (1:Fin 2)≠0 by decide),mul_one];noncomm_ring
lemma ncQW_read:ncQW (ncWord N)=ncQmat (ncX N) (ncC N):=by
 have H:=ncRingQ_words (ncX N) (ncY N);rw [ncRingWord_eq] at H
 simpa only [ncQmat,ncRingBr,ncC,br] using H
lemma ncUW_read:ncUW (ncWord N)=ncX N*ncC N+ncC N*ncX N:=by
 simp only [ncUW,ncWord_cons,ncWord_nil,Matrix.mul_one,ncC,ncX,ncY,br];noncomm_ring
lemma ncQ_shift{R:Type*}[CommRing R](X C:Mat N R)(t:R):ncQmat (X+t•1) C=ncQmat X C+t•(X*C+C*X)+t^2•C:=by
 unfold ncQmat
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,smul_add,smul_sub,smul_smul,pow_two]
 abel
def ncShift(N:ℕ):Poly 2 N:=ic 2 N*trace (ncX N)
lemma ncX_decomp:ncX N=S (N:=N) (0:Fin 2)+ncShift N•1:=by unfold S ncShift;unfold ncX;abel
lemma ncX_trace(hN:0<N):trace (ncX N)=(N:Poly 2 N)*ncShift N:=by
 conv_lhs=>rw [ncX_decomp]
 simp only [Matrix.trace_add,Matrix.trace_smul,S_trace hN,zero_add,smul_eq_mul,Matrix.trace_one,Fintype.card_fin];ring
lemma ncX_trace_sq(hN:0<N):trace (ncX N*ncX N)=ncA N+(N:Poly 2 N)*(ncShift N)^2:=by
 have A:ncA N=trace (S (N:=N) (0:Fin 2)*S 0):=by simp only [ncA,invCoord,Matrix.cons_val_zero]
 rw [A];conv_lhs=>rw [ncX_decomp]
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,smul_smul,Matrix.trace_add,Matrix.trace_smul,S_trace hN,smul_zero,zero_add,add_zero,smul_eq_mul,Matrix.trace_one,Fintype.card_fin]
 ring
theorem actual_ncR_low_centered(hN:0<N):bksLowRead 0 1 (ncR N)=(10*(N:Poly 2 N))•ncQmat (S (N:=N) (0:Fin 2)) (ncC N)+(10*ncA N)•ncC N:=by
 have Q:ncQmat (ncX N) (ncC N)=ncQmat (S (N:=N) (0:Fin 2)) (ncC N)+ncShift N•(S 0*ncC N+ncC N*S 0)+(ncShift N)^2•ncC N:=by rw [ncX_decomp,ncQ_shift]
 have U:ncX N*ncC N+ncC N*ncX N=(S (N:=N) (0:Fin 2)*ncC N+ncC N*S 0)+(2*ncShift N)•ncC N:=by
   rw [ncX_decomp];simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one]
   apply Matrix.ext;intro i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
 rw [actual_ncR_low_words,ncQW_read,ncUW_read,Q,U,ncX_trace hN,ncX_trace_sq hN]
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,pow_two]
 ring
#print axioms ncQ_shift
#print axioms actual_ncR_low_centered
end AdS5CFT4.Protected.TwoLoopBPS
