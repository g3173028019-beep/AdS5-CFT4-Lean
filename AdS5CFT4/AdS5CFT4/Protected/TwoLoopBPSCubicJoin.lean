import AdS5CFT4.Protected.TwoLoopBPSProductCuts
import AdS5CFT4.SUSY.SU2TwoLoopGeneralPairGap
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (U3 core joinEight markedPair pair_pr_trace_sew pair_qr_trace_sew)
open scoped Classical BigOperators
variable {K N:ℕ}
def purePairLeft(a b:Fin K)(k l:ℕ):Poly K N:=
 ∑j∈range (k+1),joinEight ((S b)^(l+1)) (S a) (br (S a) (S b)) ((S a)^j) ((S a)^(k-j))
def purePairRight(a b:Fin K)(k l:ℕ):Poly K N:=
 ∑j∈range (l+1),joinEight ((S a)^(k+1)) (S b) (br (S a) (S b)) ((S b)^j) ((S b)^(l-j))
theorem actual_pure_pair_U3_left(a b:Fin K)(h:a≠b)(k l:ℕ):
 U3 a b a (purePair N a b k l)=purePairCharge k l • purePairLeft (N:=N) a b k l:=by
 unfold U3
 simp_rw [actual_pure_pair_d3_left a b h,mul_smul_comm,←Finset.smul_sum]
 apply congrArg (fun z:Poly K N=>purePairCharge k l • z)
 unfold firstMark secondMark purePairLeft
 simp_rw [sum_mul,mul_sum,Finset.sum_comm (s:=(univ:Finset (Ix N))) (t:=range (k+1))]
 apply sum_congr rfl;intro j _
 exact pair_pr_trace_sew (ic K N) (br (S a) (S b)) (S a) ((S a)^j) ((S a)^(k-j)) ((S b)^(l+1))
theorem actual_pure_pair_U3_right(a b:Fin K)(h:a≠b)(k l:ℕ):
 U3 a b b (purePair N a b k l)=purePairCharge k l • (-purePairRight (N:=N) a b k l):=by
 unfold U3
 simp_rw [actual_pure_pair_d3_right a b h,mul_smul_comm,←Finset.smul_sum]
 apply congrArg (fun z:Poly K N=>purePairCharge k l • z)
 unfold firstMark secondMark purePairRight
 simp_rw [mul_sum,Finset.sum_comm (s:=(univ:Finset (Ix N))) (t:=range (l+1))]
 rw [←sum_neg_distrib]
 apply sum_congr rfl;intro j _
 calc
  _ = ∑p:Ix N,∑q:Ix N,∑r:Ix N,core (br (S a) (S b)) (S b) p q r * markedPair ((S b)^j) ((S b)^(l-j)) ((S a)^(k+1)) (PE (ic K N) q) (PE (ic K N) p) (PE (ic K N) r) :=by
     apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;apply sum_congr rfl;intro r _
     unfold markedPair
     rw [mul_comm (trace (PE (ic K N) p*(S a)^(k+1))) (trace (PE (ic K N) q*(S b)^j*PE (ic K N) r*(S b)^(l-j)))]
  _ = _ := pair_qr_trace_sew (ic K N) (br (S a) (S b)) (S b) ((S b)^j) ((S b)^(l-j)) ((S a)^(k+1))
#print axioms actual_pure_pair_U3_left
#print axioms actual_pure_pair_U3_right
end AdS5CFT4.Protected.TwoLoopBPS
