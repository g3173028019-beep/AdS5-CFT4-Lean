import AdS5CFT4.Protected.BKSActualTwoLoopKernel
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (U3 core d3 trace_br_first)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma actual_core_jacobi{R:Type*}[CommRing R](C B M T:Mat N R):
 trace (br C T*br M B)=trace (br C B*br M T)-trace (br C M*br B T):=by
 rw [trace_br_first,trace_br_first,trace_br_first,←Matrix.trace_sub,←mul_sub]
 have E:br T (br M B)=br B (br M T)-br M (br B T):=by unfold br;noncomm_ring
 rw [E]
def bksDirectColor{R:Type*}[CommRing R](C B:Mat N R)(p q r:Ix N):R:=trace (br C B*br (br (E (d p)) (E (d q))) (E (d r)))
def bksCorrColor{R:Type*}[CommRing R](C B:Mat N R)(p q r:Ix N):R:=trace (br C (br (E (d p)) (E (d q)))*br B (E (d r)))
def bksDirect(a b c:Fin K)(F:Poly K N):Poly K N:=∑p:Ix N,∑q:Ix N,∑r:Ix N,bksDirectColor (br (S a) (S b)) (S c) p q r*d3 a b c p q r F
def bksCorr(a b c:Fin K)(F:Poly K N):Poly K N:=∑p:Ix N,∑q:Ix N,∑r:Ix N,bksCorrColor (br (S a) (S b)) (S c) p q r*d3 a b c p q r F
theorem actual_U3_Jacobi(a b c:Fin K)(F:Poly K N):U3 a b c F=bksDirect a b c F-bksCorr a b c F:=by
 have T(p q r:Ix N):core (br (S (N:=N) a) (S b)) (S c) p q r=bksDirectColor (br (S a) (S b)) (S c) p q r-bksCorrColor (br (S a) (S b)) (S c) p q r:=actual_core_jacobi _ _ _ _
 simp only [U3,bksDirect,bksCorr,T,sub_mul,sum_sub_distrib]
def corrLinear{R:Type*}[CommRing R](C B T:Mat N R):Mat N R→ₗ[R]R where
 toFun M:=trace (br C M*br B T)
 map_add' A D:=by
   have E:br C (A+D)=br C A+br C D:=by unfold br;noncomm_ring
   rw [E,add_mul,Matrix.trace_add]
 map_smul' r A:=by
   have E:br C (r•A)=r•br C A:=by unfold br;rw [mul_smul_comm,smul_mul_assoc,smul_sub]
   rw [E,smul_mul_assoc,Matrix.trace_smul];rfl
def correctionMatrix(a b c:Fin K)(F:Poly K N):Mat N (Poly K N):=∑r:Ix N,br (dm c r (bksLowRead a b F)) (br (S c) (E (d r)))
theorem actual_corrMatrix_read(a b c:Fin K)(F:Poly K N):bksCorr a b c F=trace (br (S a) (S b)*correctionMatrix a b c F):=by
 let w(p q r:Ix N):Poly K N:=bksCorrColor (br (S a) (S b)) (S c) p q r*d3 a b c p q r F
 change (∑p:Ix N,∑q:Ix N,∑r:Ix N,w p q r)=_
 conv_lhs=>enter [2,p];rw [sum_comm]
 rw [sum_comm]
 unfold correctionMatrix
 rw [Matrix.mul_sum,Matrix.trace_sum]
 apply sum_congr rfl;intro r _
 rw [←trace_br_first]
 change (∑p:Ix N,∑q:Ix N,w p q r)=corrLinear (br (S a) (S b)) (S c) (E (d r)) (dm c r (bksLowRead a b F))
 rw [actual_bks_low_derivative,map_sum]
 simp_rw [map_sum,map_smul]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
 unfold w bksCorrColor
 change _=d3 a b c p q r F•trace (br (br (S a) (S b)) (br (E (d p)) (E (d q)))*br (S c) (E (d r)))
 rw [smul_eq_mul,mul_comm]
#print axioms actual_core_jacobi
#print axioms actual_U3_Jacobi
#print axioms actual_corrMatrix_read
end AdS5CFT4.Protected.TwoLoopBPS
