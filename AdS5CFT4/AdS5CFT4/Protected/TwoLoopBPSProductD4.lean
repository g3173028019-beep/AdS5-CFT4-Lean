import AdS5CFT4.Protected.TwoLoopBPSQuadraticJoin
import AdS5CFT4.Protected.TwoLoopBPSCubicJoin
import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 Q4_read)
open scoped Classical BigOperators
theorem actual_pure_pair_D2(N k l:ℕ):
 D2 0 1 (purePair N (0:Fin 2) 1 k l)=purePairCharge k l • (-2*purePairQuadratic (N:=N) (0:Fin 2) 1 k l):=by
 rw [D2,actual_pure_pair_U2 0 1 (by decide)]
 simp only [nsmul_eq_mul];ring
theorem actual_pure_pair_D4(N k l:ℕ):
 D4 (purePair N (0:Fin 2) 1 k l)=purePairCharge k l •
 (2*purePairRight (N:=N) (0:Fin 2) 1 k l-2*purePairLeft (N:=N) (0:Fin 2) 1 k l+4*(N:Poly 2 N)*purePairQuadratic (N:=N) (0:Fin 2) 1 k l):=by
 rw [D4,actual_pure_pair_U3_right 0 1 (by decide),actual_pure_pair_U3_left 0 1 (by decide),Q4_read,actual_pure_pair_D2]
 simp only [nsmul_eq_mul];ring
#print axioms actual_pure_pair_D2
#print axioms actual_pure_pair_D4
end AdS5CFT4.Protected.TwoLoopBPS
