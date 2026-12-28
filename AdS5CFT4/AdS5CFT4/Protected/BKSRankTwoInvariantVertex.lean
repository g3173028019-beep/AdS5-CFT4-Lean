import AdS5CFT4.Protected.BKSInvariantDirectMatrices
import AdS5CFT4.Protected.BKSRankTwoCubicTrace
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical BigOperators
variable {N:ℕ}
lemma invCoord_gauss(r:Fin 3)(u v:Fin N):totalGauss u v (invCoord N r)=0:=by
 fin_cases r
 · have H:=actual_gauss_trace_word (N:=N) true [0,0] u v
   simpa [invCoord,gaugeTrace,gaugeWord,gaugeLetter] using H
 · have H:=actual_gauss_trace_word (N:=N) true [0,1] u v
   simpa [invCoord,gaugeTrace,gaugeWord,gaugeLetter] using H
 · have H:=actual_gauss_trace_word (N:=N) true [1,1] u v
   simpa [invCoord,gaugeTrace,gaugeWord,gaugeLetter] using H
theorem actual_inv_gauss(F:InvPoly)(u v:Fin N):totalGauss u v (invPull N F)=0:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw [invPull_C,totalGauss_C]
 | add f g hf hg=>rw [map_add,totalGauss_add,hf,hg,add_zero]
 | mul_X f k hf=>rw [map_mul,invPull_X,totalGauss_product,hf,invCoord_gauss,zero_mul,mul_zero,add_zero]
def invDiscr:InvPoly:=X 0*X 2-(X 1)^2
lemma actual_rank2_discr:invPull 2 invDiscr=rank2GramDisc (S (N:=2) (0:Fin 2)) (S 1):=by
 simp only [invDiscr,map_mul,map_sub,map_pow,invPull_X,invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,rank2GramDisc]
theorem actual_rank2_D2(F:InvPoly):D2 0 1 (invPull 2 F)=4*invPull 2 invDiscr*invQ 2 F:=by
 rw [D2,actual_U2_lowRead,invQ_low (by decide:0<2),mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
 change -2*(invQ 2 F*trace (invComm 2*invComm 2))=_
 unfold invComm
 rw [rank2_trace_comm_square _ _ (S_trace (by decide) 0) (S_trace (by decide) 1),←actual_rank2_discr]
 ring
theorem actual_rank2_direct_sum(F:InvPoly):bksDirect 0 1 0 (invPull 2 F)+bksDirect 0 1 1 (invPull 2 F)=
 8*invPull 2 invDiscr*(2*invQ 2 F+invCoord 2 0*invQd 2 F 0+invCoord 2 1*invQd 2 F 1+invCoord 2 2*invQd 2 F 2):=by
 rw [actual_directMatrix_read,actual_directMatrix_read]
 change trace (invCubic 2 0*directMatrix 0 1 0 (invPull 2 F))+trace (invCubic 2 1*directMatrix 0 1 1 (invPull 2 F))=_
 rw [actual_inv_directX (by decide:0<2),actual_inv_directY (by decide:0<2)]
 simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 unfold invCubic invComm
 let A:Mat 2 (Poly 2 2):=S 0
 let B:Mat 2 (Poly 2 2):=S 1
 have hA:trace A=0:=S_trace (by decide) 0
 have hB:trace B=0:=S_trace (by decide) 1
 rw [rank2_trace_XY A B hA hB,rank2_trace_YX A B hA hB,rank2_trace_cubicXX A B hA hB,rank2_trace_cubicYY A B hA hB,Matrix.trace_mul_comm (br (br A B) B) (br (br A B) A),rank2_trace_cubicXY A B hA hB]
 rw [←actual_rank2_discr]
 simp only [invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,A,B]
 norm_num <;> ring
theorem actual_rank2_D4(F:InvPoly):D4 (invPull 2 F)= -16*invPull 2 invDiscr*(2*invQ 2 F+invCoord 2 0*invQd 2 F 0+invCoord 2 1*invQd 2 F 1+invCoord 2 2*invQd 2 F 2):=by
 rw [actual_BKS_D4_gauss_direct _ (actual_inv_gauss F),actual_rank2_direct_sum];ring
#print axioms actual_inv_gauss
#print axioms actual_rank2_D2
#print axioms actual_rank2_direct_sum
#print axioms actual_rank2_D4
end AdS5CFT4.Protected.TwoLoopBPS
