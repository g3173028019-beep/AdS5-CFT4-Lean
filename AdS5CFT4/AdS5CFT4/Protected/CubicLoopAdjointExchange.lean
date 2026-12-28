import AdS5CFT4.Protected.CubicLoopColorWard
/-! Two commutator insertions close into the genuine adjoint color
trace. The adjoint action is computed on the original matrix
coordinate endomorphisms, including the exactly null singlet. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Kronecker Classical
variable {N:ℕ}

def adjAct(B:M N):E N:=left B-right B

lemma actual_adjAct(B C:M N):adjAct B*ᵥflat C=flat (lie B C):=by
 rw [adjAct,sub_mulVec,left_vec,right_vec]
 rfl

lemma lie_center_free(A B:M N):lie A (centeredMatrix B)=lie A B:=by
 simp only [lie,centeredMatrix,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
 abel

lemma adj_entry(B:M N)(i j:I N):adjAct B i j=trace (lie B (T j)*T (swap i)):=by
 have E:=congrFun (actual_adjAct B (unit j)) i
 rw [flat_unit,mulVec_single_one,←lie_center_free B (unit j)] at E
 change adjAct B i j=(lie B (T j)) i.1 i.2 at E
 rw [E,trace_dual_center,centeredMatrix,lie_trace,mul_zero,zero_smul,sub_zero]

theorem adj_trace_two(A B:M N)(hA:trace A=0)(hB:trace B=0):
 trace (adjAct A*adjAct B)=2*(N:ℂ)*trace (A*B):=by
 simp only [adjAct,left,right,sub_mul,mul_sub,trace_sub,←mul_kronecker_mul,one_mul,mul_one,
   trace_kronecker,←transpose_mul,trace_transpose,trace_one,Fintype.card_fin,hA,hB,zero_mul,mul_zero,sub_zero]
 rw [trace_mul_comm B A]
 ring

def exchange(A B:M N):ℂ:=∑i:I N,∑j:I N,
 trace (T i*lie A (T (swap j)))*trace (T j*lie B (T (swap i)))

lemma swap_swap(i:I N):swap (swap i)=i:=by cases i;rfl

theorem exchange_trace(A B:M N):exchange A B=trace (adjAct A*adjAct B):=by
 unfold exchange
 conv_lhs => rw [←Equiv.sum_comp (swapEquiv N)]
 change (∑i:I N,∑j:I N,trace (T (swap i)*lie A (T (swap j)))*trace (T j*lie B (T (swap (swap i)))))=_
 simp only [swap_swap]
 simp only [trace,diag_apply,Matrix.mul_apply,adj_entry]
 apply sum_congr rfl
 intro i hi
 rw [←Equiv.sum_comp (swapEquiv N)]
 change (∑j:I N,trace (T (swap i)*lie A (T (swap (swap j))))*trace (T (swap j)*lie B (T i)))=_
 simp only [swap_swap]
 apply sum_congr rfl
 intro j hj
 rw [trace_mul_comm (T (swap i)),trace_mul_comm (T (swap j))]
 simp only [trace,diag_apply,Matrix.mul_apply]

def contractedExchange(N:ℕ):ℂ:=∑b:I N,exchange (T b) (T (swap b))

theorem actual_contracted_exchange(hN:N≠0):
 contractedExchange N=2*(N:ℂ)*((N:ℂ)^2-1):=by
 unfold contractedExchange
 simp_rw [exchange_trace,adj_trace_two _ _ (T_trace hN _) (T_trace hN _),←mul_sum]
 have H:(∑b:I N,trace (T b*T (swap b)))=trace (traceless N):=by
  simp only [traceless_entry hN,trace,diag_apply]
 rw [H,trace_traceless hN]

#print axioms adj_trace_two
#print axioms actual_contracted_exchange
end AdS5CFT4.Protected.CubicColor
