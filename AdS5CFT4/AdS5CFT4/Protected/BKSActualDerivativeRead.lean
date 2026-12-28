import AdS5CFT4.Protected.TwoLoopBPSMeasuredCubicGap
import AdS5CFT4.Protected.FiniteColorScalarHolomorphicPair
import AdS5CFT4.SUSY.SU2TwoLoopPairVertex
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (U2 kappa)
open AdS5CFT4.Protected.MultiFlavorJM (scalarBrCoeff scalarPairLow actual_scalar_low_sew)
open scoped Classical BigOperators
variable {K N:ℕ}
def bksLowRead(a b:Fin K)(F:Poly K N):Mat N (Poly K N):=
 ∑p:Ix N,∑q:Ix N,(pderiv (b,q) (pderiv (a,p) F))•br (E (d p)) (E (d q))
lemma bks_transposed_color_entry(p q:Ix N)(i j:Fin N):
 (br (E (d p):Mat N (Poly K N)) (E (d q))) i j= -C (scalarBrCoeff p q j i):=by
 have T:br (E (d p):Mat N ℂ) (E (d q))= -(br (E p:Mat N ℂ) (E q)).transpose:=by
   unfold br;rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,E_trans,E_trans];abel
 have A:=congrArg (fun W:Mat N (Poly K N)=>W i j) (map_color_br (C:ℂ→+*Poly K N) (E (d p)) (E (d q)))
 simp only [map_color_E] at A
 change C ((br (E (d p):Mat N ℂ) (E (d q))) i j)=_ at A
 rw [←A,T,Matrix.neg_apply,Matrix.transpose_apply,map_neg]
 rfl
theorem actual_bks_lowRead(a b:Fin K)(F:Poly K N):
 bksLowRead a b F= -Matrix.transpose (fun i j:Fin N=>scalarPairLow a b (i,j) F :Mat N (Poly K N)):=by
 ext i j
 simp only [bksLowRead,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,Matrix.transpose_apply,bks_transposed_color_entry]
 have A(p q:Ix N):pderiv (b,q) (pderiv (a,p) F)*(-C (scalarBrCoeff p q j i))= -(scalarBrCoeff p q j i • pderiv (b,q) (pderiv (a,p) F)):=by
   rw [MvPolynomial.smul_eq_C_mul];ring
 simp_rw [A,sum_neg_distrib]
 have T:=actual_scalar_low_sew (N:=N) a b (j,i) F
 rw [Fintype.sum_prod_type] at T
 rw [T]
 rfl
theorem actual_U2_lowRead(a b:Fin K)(F:Poly K N):
 U2 a b F=trace (br (S a) (S b)*bksLowRead a b F):=by
 unfold U2 bksLowRead kappa
 simp only [Matrix.mul_sum,Matrix.trace_sum,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;ring
#print axioms actual_bks_lowRead
#print axioms actual_U2_lowRead
end AdS5CFT4.Protected.TwoLoopBPS
