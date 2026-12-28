import AdS5CFT4.Protected.TwoLoopBPSProductCuts
import AdS5CFT4.SUSY.SU2TwoLoopPairVertex
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (kappa kappa_p U2 D2 trace_br_first)
open scoped Classical BigOperators
variable {K N:ℕ}
theorem actual_kappa_join_distinct{R:Type*}[CommRing R](α:R)(C X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,kappa C p q*(trace (PE α p*X)*trace (PE α q*Y)))=trace (C*br X Y):=by
 have F (q:Ix N):(∑p:Ix N,kappa C p q*trace (PE α p*X))=trace (br (E (d q)) C*X):=by
   simp_rw [kappa_p]
   have J:=pe_selector α (br (E (d q)) C) (trace_br_zero _ _) (jRead X 1)
   have T:(∑p:Ix N,trace (E (d p)*br (E (d q)) C)*trace (PE α p*X))=∑p:Ix N,trace (E (d p)*br (E (d q)) C)*trace (E p*X):=by simpa [jRead,smul_eq_mul] using J
   rw [T,fusion]
 rw [sum_comm]
 have Q (q:Ix N):(∑p:Ix N,kappa C p q*(trace (PE α p*X)*trace (PE α q*Y)))=trace (br (E (d q)) C*X)*trace (PE α q*Y):=by
   simp_rw [←mul_assoc];rw [←sum_mul,F]
 simp_rw [Q,trace_br_first]
 have J:=pe_selector α (br C X) (trace_br_zero _ _) (jRead Y 1)
 have T:(∑q:Ix N,trace (E (d q)*br C X)*trace (PE α q*Y))=∑q:Ix N,trace (E (d q)*br C X)*trace (E q*Y):=by simpa [jRead,smul_eq_mul] using J
 rw [T,fusion,trace_br_first]
def purePairQuadratic(a b:Fin K)(k l:ℕ):Poly K N:=trace (br (S a) (S b)*br ((S a)^(k+1)) ((S b)^(l+1)))
theorem actual_pure_pair_U2(a b:Fin K)(h:a≠b)(k l:ℕ):
 U2 a b (purePair N a b k l)=purePairCharge k l • purePairQuadratic (N:=N) a b k l:=by
 unfold U2
 simp_rw [actual_pure_pair_d2 a b h,mul_smul_comm,←Finset.smul_sum]
 unfold firstMark purePairQuadratic
 exact congrArg (fun z:Poly K N=>purePairCharge k l • z) (actual_kappa_join_distinct (ic K N) (br (S a) (S b)) ((S a)^(k+1)) ((S b)^(l+1)))
#print axioms actual_kappa_join_distinct
#print axioms actual_pure_pair_U2
end AdS5CFT4.Protected.TwoLoopBPS
