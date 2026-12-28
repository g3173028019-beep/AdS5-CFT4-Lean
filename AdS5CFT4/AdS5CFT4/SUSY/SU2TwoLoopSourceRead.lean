import AdS5CFT4.SUSY.SU2TwoLoopPairVertex
import AdS5CFT4.SUSY.SU2TwoLoopSpectatorRead
/-! BKS original D2 and D4 differential action on the two
physical length-four single traces. Factors of N are read
from actual color sums, not symbolic abstract trace vectors.
The quartic commutator operator is an exact finite-rank
two-loop eigenoperator where it survives the trace relations. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def D4{N:ℕ}(F:Poly 2 N):Poly 2 N:= -2*U3 0 1 1 F-2*U3 0 1 0 F+Q4 0 1 F
lemma pair_Xtr{N:ℕ}(hN:0<N)(a b:Fin 2):
 pairF 0 1 (S (N:=N) a) (S b)=0:=by
 simp only [pairF,S_trace hN,mul_zero,zero_mul,sub_self]
lemma pair_1X{N:ℕ}(X:Mat N (Poly 2 N)):
 pairF 0 1 1 X= -(N:Poly 2 N)*trace (X*br P Z):=by
 simp only [pairF,Matrix.mul_one,trace_br_zero,zero_mul,Matrix.trace_one,Fintype.card_fin,zero_sub,neg_mul]
lemma pair_X1{N:ℕ}(X:Mat N (Poly 2 N)):
 pairF 0 1 X 1=(N:Poly 2 N)*trace (br P Z*X):=by
 simp only [pairF,Matrix.one_mul,trace_br_zero,mul_zero,Matrix.trace_one,Fintype.card_fin,sub_zero,mul_comm]
lemma trPZC(N:ℕ):trace (P*Z*br (P (N:=N)) Z)=dif N:=by
 have E:trace (P*Z*br (P (N:=N)) Z)=trace (Z*br P Z*P):=by
   rw [show P*Z*br (P (N:=N)) Z=P*(Z*br P Z) by simp [mul_assoc],Matrix.trace_mul_comm]
 rw [E,cReadZP]
lemma trZPC(N:ℕ):trace (Z*P*br (P (N:=N)) Z)= -dif N:=by
 have E:trace (Z*P*br (P (N:=N)) Z)=trace (P*br P Z*Z):=by
   rw [show Z*P*br (P (N:=N)) Z=Z*(P*br P Z) by simp [mul_assoc],Matrix.trace_mul_comm]
 rw [E,cReadPZ]
lemma trCPZ(N:ℕ):trace (br (P (N:=N)) Z*(P*Z))=dif N:=by
 rw [Matrix.trace_mul_comm];exact trPZC N
lemma trCZP(N:ℕ):trace (br (P (N:=N)) Z*(Z*P))= -dif N:=by
 rw [Matrix.trace_mul_comm];exact trZPC N
lemma U2_A(N:ℕ):U2 0 1 (A4 N)= -4*(N:Poly 2 N)*dif N:=by
 rw [A4,actual_U2_T4]
 norm_num [δ,pairCut]
 simp only [pair_1X,pair_X1,trPZC,trZPC,trCPZ,trCZP]
 ring
lemma U2_B{N:ℕ}(hN:0<N):U2 0 1 (B4 N)=2*(N:Poly 2 N)*dif N:=by
 rw [B4,actual_U2_T4]
 norm_num [δ,pairCut]
 simp only [pair_Xtr hN,pair_1X,pair_X1,trPZC,trZPC,trCPZ,trCZP,zero_add,add_zero]
 ring
theorem D4_A{N:ℕ}(hN:0<N):D4 (A4 N)= -32*(N:Poly 2 N)^2*dif N:=by
 rw [D4,Q4_read,U3_alternating_z hN,U3_alternating_p hN,D2,U2_A]
 ring
theorem D4_B{N:ℕ}(hN:0<N):D4 (B4 N)=16*(N:Poly 2 N)^2*dif N:=by
 rw [D4,Q4_read,U3_adjacent_z hN,U3_adjacent_p hN,D2,U2_B hN]
 ring
lemma U2_sub{K N:ℕ}(φ Z:Fin K)(F G:Poly K N):
 U2 φ Z (F-G)=U2 φ Z F-U2 φ Z G:=by
 simp only [U2,map_sub,mul_sub,Finset.sum_sub_distrib]
lemma U3_sub{K N:ℕ}(φ Z B:Fin K)(F G:Poly K N):
 U3 φ Z B (F-G)=U3 φ Z B F-U3 φ Z B G:=by
 simp only [U3,d3,map_sub,mul_sub,Finset.sum_sub_distrib]
lemma D4_sub{N:ℕ}(F G:Poly 2 N):D4 (F-G)=D4 F-D4 G:=by
 simp only [D4,Q4_read,D2,U2_sub,U3_sub,mul_sub]
 ring
theorem physical_two_loop_eigen{N:ℕ}(hN:0<N):
 D4 (dif N)= -48*(N:Poly 2 N)^2*dif N:=by
 conv_lhs=>rw [dif,D4_sub,D4_A hN,D4_B hN]
 ring
theorem physical_one_loop_eigen{N:ℕ}(hN:0<N):
 D2 0 1 (dif N)=12*(N:Poly 2 N)*dif N:=by
 conv_lhs=>rw [D2,dif,U2_sub,U2_A,U2_B hN]
 ring
#print axioms D4_A
#print axioms D4_B
#print axioms physical_two_loop_eigen
#print axioms physical_one_loop_eigen
end AdS5CFT4.SUSY.SU2TwoLoop
