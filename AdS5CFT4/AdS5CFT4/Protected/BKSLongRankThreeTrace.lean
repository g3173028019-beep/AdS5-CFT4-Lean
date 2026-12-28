import AdS5CFT4.Protected.BKSCommWitnessProductLow
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncRank3_last{R:Type*}[CommRing R](X:Mat 3 R)(h:trace X=0):X 2 2= -X 0 0-X 1 1:=by
 simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
 change X 0 0+(X 1 1+X 2 2)=0 at h
 linear_combination h
set_option maxHeartbeats 600000 in
lemma ncRank3_polarized{R:Type*}[CommRing R](X Y:Mat 3 R)(hx:trace X=0)(hy:trace Y=0):4*trace (X*X*Y*Y)+2*trace (X*Y*X*Y)=trace (X*X)*trace (Y*Y)+2*(trace (X*Y))^2:=by
 have hX:=ncRank3_last X hx;have hY:=ncRank3_last Y hy
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 norm_num
 simp only [hX,hY]
 ring
lemma ncTrace_br_square{R:Type*}[CommRing R](A B:Mat N R):trace (br A B*br A B)=2*trace (A*B*A*B)-2*trace (A*A*B*B):=by
 have U:trace ((A*B)*(B*A))=trace (A*A*B*B):=by
   rw [←mul_assoc (A*B) B A,Matrix.trace_mul_comm ((A*B)*B) A];simp only [Matrix.mul_assoc]
 have V:trace ((B*A)*(A*B))=trace (A*A*B*B):=by rw [Matrix.trace_mul_comm (B*A) (A*B),U]
 have W:trace ((B*A)*(B*A))=trace (A*B*A*B):=by
   rw [mul_assoc B A (B*A),Matrix.trace_mul_comm B (A*(B*A))];simp only [Matrix.mul_assoc]
 unfold br
 simp only [sub_mul,mul_sub,Matrix.trace_sub]
 rw [U,V,W];simp only [Matrix.mul_assoc];ring
def ncS4(N:ℕ):Poly 2 N:=trace (ncC N*S (N:=N) (0:Fin 2)*ncC N*S 0)
def ncT4(N:ℕ):Poly 2 N:=trace (ncC N*ncC N*S (N:=N) (0:Fin 2)*S 0)
lemma ncR_trace_read:ncR N=2*ncS4 N-2*ncT4 N:=by
 have H:ncCX N=br (ncC N) (S (N:=N) (0:Fin 2)):=by rw [bks_br_center_right];rfl
 rw [ncR,H,ncTrace_br_square];rfl
lemma nc_trace_C_X:trace (ncC N*S (N:=N) (0:Fin 2))=0:=by
 rw [ncC_center,invComm,trace_br_sew];simp [br]
theorem actual_ncRank3_relation:2*ncR 3=6*ncS4 3-ncA 3*ncK 3:=by
 have hC:trace (ncC 3)=0:=trace_br_zero _ _
 have hX:trace (S (N:=3) (0:Fin 2))=0:=S_trace (by decide) 0
 have H:=ncRank3_polarized (ncC 3) (S (N:=3) (0:Fin 2)) hC hX
 rw [nc_trace_C_X,zero_pow (by decide),mul_zero,add_zero] at H
 have J:4*ncT4 3+2*ncS4 3=ncK 3*ncA 3:=by simpa only [ncT4,ncS4,ncK,ncA,invCoord,Matrix.cons_val_zero] using H
 rw [ncR_trace_read];linear_combination -J
#print axioms ncRank3_polarized
#print axioms ncR_trace_read
#print axioms actual_ncRank3_relation
end AdS5CFT4.Protected.TwoLoopBPS
