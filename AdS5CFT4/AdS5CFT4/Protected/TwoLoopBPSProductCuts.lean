import AdS5CFT4.Protected.TwoLoopBPSPowerDerivatives
import AdS5CFT4.SUSY.SU2TwoLoopTraceVertex
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (d3)
open scoped Classical BigOperators
variable {K N:ℕ}
def purePair(N:ℕ)(a b:Fin K)(k l:ℕ):Poly K N:=pureTrace N a (k+2)*pureTrace N b (l+2)
def purePairCharge(k l:ℕ):ℕ:=(k+2)*(l+2)
lemma actual_first_mark_deriv(a:Fin K)(p q:Ix N)(k:ℕ):pderiv (a,q) (firstMark a p (k+1))=secondMark a p q k:=by
 unfold firstMark secondMark
 rw [dm_trace,dm_mul,dm_PE,zero_mul,zero_add,dm_centered_power_same,Matrix.mul_sum,Matrix.trace_sum]
 simp only [Nat.add_one_sub_one,Matrix.mul_assoc]
theorem actual_pure_pair_d2(a b:Fin K)(h:a≠b)(p q:Ix N)(k l:ℕ):
 pderiv (b,q) (pderiv (a,p) (purePair N a b k l))=purePairCharge k l • (firstMark a p (k+1)*firstMark b q (l+1)):=by
 have A:pderiv (a,p) (pureTrace N a (k+2))=(k+2)•firstMark a p (k+1):=actual_pure_trace_first a p (k+1)
 have B:pderiv (b,q) (pureTrace N b (l+2))=(l+2)•firstMark b q (l+1):=actual_pure_trace_first b q (l+1)
 unfold purePair
 rw [pderiv_mul,actual_pure_trace_off a b h p, mul_zero,add_zero,A,pderiv_mul,map_nsmul,actual_first_mark_off b a h.symm q p,nsmul_zero,zero_mul,zero_add,B]
 simp only [purePairCharge,nsmul_eq_mul,Nat.cast_mul] <;> ring
theorem actual_pure_pair_d3_left(a b:Fin K)(h:a≠b)(p q r:Ix N)(k l:ℕ):
 d3 a b a p q r (purePair N a b k l)=purePairCharge k l • (secondMark a p r k*firstMark b q (l+1)):=by
 rw [d3,actual_pure_pair_d2 a b h,map_nsmul,pderiv_mul,actual_first_mark_deriv,actual_first_mark_off a b h r q,mul_zero,add_zero]
theorem actual_pure_pair_d3_right(a b:Fin K)(h:a≠b)(p q r:Ix N)(k l:ℕ):
 d3 a b b p q r (purePair N a b k l)=purePairCharge k l • (firstMark a p (k+1)*secondMark b q r l):=by
 rw [d3,actual_pure_pair_d2 a b h,map_nsmul,pderiv_mul,actual_first_mark_off b a h.symm r p,zero_mul,zero_add,actual_first_mark_deriv]
#print axioms actual_pure_pair_d2
#print axioms actual_pure_pair_d3_left
#print axioms actual_pure_pair_d3_right
end AdS5CFT4.Protected.TwoLoopBPS
