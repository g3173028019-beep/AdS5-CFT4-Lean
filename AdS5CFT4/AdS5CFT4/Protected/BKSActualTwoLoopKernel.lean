import AdS5CFT4.Protected.BKSActualOneLoopBinding
import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 U3 Q4_read core d3)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma actual_bks_low_derivative(a b c:Fin K)(r:Ix N)(F:Poly K N):
 dm c r (bksLowRead a b F)=∑p:Ix N,∑q:Ix N,d3 a b c p q r F•br (E (d p)) (E (d q)):=by
 ext i j
 simp only [dm,bksLowRead,Matrix.sum_apply,map_sum,Matrix.smul_apply,smul_eq_mul,pderiv_mul,d3,bks_transposed_color_entry,map_neg,pderiv_C,neg_zero,mul_zero,add_zero]
def bksCoreLinear{R:Type*}[CommRing R](C B T:Mat N R):Mat N R→ₗ[R]R where
 toFun M:=trace (br C T*br M B)
 map_add' A D:=by
   have E:br (A+D) B=br A B+br D B:=by unfold br;noncomm_ring
   rw [E,mul_add,Matrix.trace_add]
 map_smul' r A:=by
   have E:br (r•A) B=r•br A B:=by unfold br;rw [smul_mul_assoc,mul_smul_comm,smul_sub]
   rw [E,mul_smul_comm,Matrix.trace_smul];rfl
theorem actual_U3_lowRead(a b c:Fin K)(F:Poly K N):
 U3 a b c F=∑r:Ix N,bksCoreLinear (br (S a) (S b)) (S c) (E (d r)) (dm c r (bksLowRead a b F)):=by
 let w(p q r:Ix N):Poly K N:=core (br (S a) (S b)) (S c) p q r*d3 a b c p q r F
 change (∑p:Ix N,∑q:Ix N,∑r:Ix N,w p q r)=_
 conv_lhs=>enter [2,p];rw [sum_comm]
 rw [sum_comm]
 apply sum_congr rfl;intro r _
 rw [actual_bks_low_derivative,map_sum]
 simp_rw [map_sum,map_smul]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
 unfold w
 change core (br (S a) (S b)) (S c) p q r*d3 a b c p q r F=d3 a b c p q r F • trace (br (br (S a) (S b)) (E (d r))*br (br (E (d p)) (E (d q))) (S c))
 rw [core,smul_eq_mul,mul_comm]
theorem actual_BKS_D2_kernel_D4(F:Poly 2 N)(h:D2 0 1 F=0):D4 F=0:=by
 have L:=actual_D2_kernel_low F h
 have Z(c:Fin 2)(r:Ix N):dm c r (0:Mat N (Poly 2 N))=0:=by ext i j;simp [dm]
 have A(c:Fin 2):U3 0 1 c F=0:=by rw [actual_U3_lowRead,L];simp only [Z,map_zero,Finset.sum_const_zero]
 rw [D4,Q4_read,h,mul_zero,A,A]
 ring
#print axioms actual_bks_low_derivative
#print axioms actual_U3_lowRead
#print axioms actual_BKS_D2_kernel_D4
end AdS5CFT4.Protected.TwoLoopBPS
