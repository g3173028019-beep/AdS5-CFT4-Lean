import AdS5CFT4.Protected.BKSLongCenteredRLow
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 trace_br_first)
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncTrace_C_T:trace (ncC N*ncT N)= -ncR N:=by
 rw [Matrix.trace_mul_comm (ncC N) (ncT N),ncT,trace_br_first]
 have H:br (ncX N) (ncC N)= -ncCX N:=by unfold ncCX br;abel
 rw [H,Matrix.mul_neg,Matrix.trace_neg];rfl
lemma ncTrace_C_Q:trace (ncC N*ncQmat (S (N:=N) (0:Fin 2)) (ncC N))=ncS4 N-ncR N:=by
 let X:Mat N (Poly 2 N):=S 0
 have H:trace (ncC N*(X*X*ncC N))=ncT4 N:=by
   have E:=Matrix.trace_mul_cycle' (ncC N) (X*X) (ncC N)
   simpa only [X,ncT4,Matrix.mul_assoc] using E
 have T:trace (ncC N*(ncC N*X*X))=ncT4 N:=by simp only [X,ncT4,Matrix.mul_assoc]
 have U:trace (ncC N*(X*ncC N*X))=ncS4 N:=by simp only [X,ncS4,Matrix.mul_assoc]
 change trace (ncC N*ncQmat X (ncC N))=_
 rw [ncQmat,mul_sub,mul_add,Matrix.trace_sub,Matrix.trace_add,H,T,U,ncR_trace_read];ring
theorem actual_ncD2AK(hN:0<N):D2 0 1 (ncA N*ncK N)=12*(N:Poly 2 N)*(ncA N*ncK N)-8*ncR N:=by
 rw [D2,actual_U2_lowRead]
 change -2*trace (invComm N*bksLowRead 0 1 (ncA N*ncK N))=_
 rw [←ncC_center,actual_ncLow_AK hN]
 simp only [mul_sub,mul_smul_comm,Matrix.trace_sub,Matrix.trace_smul,MvPolynomial.smul_eq_C_mul,smul_eq_mul,ncTrace_C_T,ncK,map_mul,map_neg,map_natCast,map_ofNat]
 ring
theorem actual_ncD2R(hN:0<N):D2 0 1 (ncR N)=20*(N:Poly 2 N)*ncR N-20*(N:Poly 2 N)*ncS4 N-20*(ncA N*ncK N):=by
 rw [D2,actual_U2_lowRead]
 change -2*trace (invComm N*bksLowRead 0 1 (ncR N))=_
 rw [←ncC_center,actual_ncR_low_centered hN]
 simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,ncTrace_C_Q,ncK];ring
theorem actual_rank3_long_D2AK:D2 0 1 (ncA 3*ncK 3)=36*(ncA 3*ncK 3)-8*ncR 3:=by rw [actual_ncD2AK (by decide)];norm_num
theorem actual_rank3_long_D2R:D2 0 1 (ncR 3)= -30*(ncA 3*ncK 3)+40*ncR 3:=by rw [actual_ncD2R (by decide)];linear_combination 10*actual_ncRank3_relation
#print axioms actual_ncD2AK
#print axioms actual_ncD2R
#print axioms actual_rank3_long_D2AK
#print axioms actual_rank3_long_D2R
end AdS5CFT4.Protected.TwoLoopBPS
