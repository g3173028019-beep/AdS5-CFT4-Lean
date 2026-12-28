import AdS5CFT4.Protected.BKSDirichletCorrectionEntry
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 U2 Q4_read)
open scoped Classical BigOperators
variable {N:ℕ}
theorem actual_corrMatrix_gauss(F:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):
 correctionMatrix 0 1 0 F+correctionMatrix 0 1 1 F=(-2*(N:Poly 2 N))•bksLowRead 0 1 F:=by
 let M : Mat N (Poly 2 N) := bksLowRead 0 1 F
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 have T:correctionMatrix 0 1 0 F i j+correctionMatrix 0 1 1 F i j=∑k:Fin N,(totalGauss j k (M i k)-totalGauss k i (M k j)):=by
   rw [actual_correction_entry,actual_correction_entry,←sum_add_distrib]
   apply sum_congr rfl;intro k _;unfold totalGauss M;ring
 rw [T]
 have A(k:Fin N):totalGauss j k (M i k)=(if i=j then M k k else 0)-M i j:=by
   simpa only [if_pos rfl,if_true] using actual_totalGauss_low_entry 0 1 j k i k F (h j k)
 have B(k:Fin N):totalGauss k i (M k j)=M i j-(if j=i then M k k else 0):=by
   simpa only [if_pos rfl,if_true] using actual_totalGauss_low_entry 0 1 k i k j F (h k i)
 simp_rw [A,B]
 by_cases H:i=j
 · subst j
   simp only [if_pos rfl,if_true]
   have E(k:Fin N):M k k-M i i-(M i i-M k k)=2*M k k-2*M i i:=by ring
   rw [sum_congr rfl (fun k _=>E k),sum_sub_distrib]
   have Z:(∑k:Fin N,M k k)=0:=actual_bksLow_traceZero 0 1 F
   have X:(∑k:Fin N,2*M k k)=0:=by rw [←mul_sum,Z,mul_zero]
   have Y:(∑k:Fin N,2*M i i)=(N:Poly 2 N)*(2*M i i):=by simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   rw [X,Y];ring
 · simp only [if_neg H,if_neg (Ne.symm H),zero_sub,sub_zero]
   rw [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
theorem actual_corr_gauss_total(F:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):
 bksCorr 0 1 0 F+bksCorr 0 1 1 F= -2*(N:Poly 2 N)*U2 0 1 F:=by
 rw [actual_corrMatrix_read,actual_corrMatrix_read,←Matrix.trace_add,←mul_add,actual_corrMatrix_gauss F h,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,←actual_U2_lowRead]
theorem actual_BKS_D4_gauss_direct(F:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):
 D4 F= -2*(bksDirect 0 1 0 F+bksDirect 0 1 1 F):=by
 rw [D4,actual_U3_Jacobi,actual_U3_Jacobi,Q4_read,D2]
 have E:=actual_corr_gauss_total F h
 linear_combination 2*E
#print axioms actual_corrMatrix_gauss
#print axioms actual_corr_gauss_total
#print axioms actual_BKS_D4_gauss_direct
end AdS5CFT4.Protected.TwoLoopBPS
