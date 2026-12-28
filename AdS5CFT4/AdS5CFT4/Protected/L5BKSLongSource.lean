import AdS5CFT4.Protected.TwoLoopBPSProductD4
import AdS5CFT4.Protected.TwoLoopBPSProjectedColor
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 joinEight trace_br_first)
open scoped Classical BigOperators
variable {R:Type*}[CommRing R] {N:ℕ}
lemma br_trace_right(X Y:Mat N R):trace (br X Y*Y)=0:=by rw [trace_br_first];simp [br]
lemma trace_br_xyx(X Y:Mat N R):trace (br X Y*X*Y*X)=0:=by
 have T:trace (br X Y*X*Y*X)=trace (br X Y*(X*Y*X)):=by simp only [Matrix.mul_assoc]
 rw [T,trace_br_sew]
 have E:Y*br (X*Y*X) X=(Y*X)*(Y*(X*X))-(Y*(X*X))*(Y*X):=by unfold br;noncomm_ring
 rw [E,Matrix.trace_sub,Matrix.trace_mul_comm (Y*X) (Y*(X*X)),sub_self]
lemma trace_xyx_br(X Y:Mat N R):trace (X*Y*X*br X Y)=0:=by
 rw [Matrix.trace_mul_comm (X*Y*X) (br X Y)]
 simpa only [Matrix.mul_assoc] using trace_br_xyx X Y
lemma trace_br_square(X Y:Mat N R):trace (br X Y*br (X^2) Y)=2*trace (X*br X Y*br X Y):=by
 rw [pow_two]
 have E:br (X*X) Y=X*br X Y+br X Y*X:=by unfold br;noncomm_ring
 rw [E,mul_add,Matrix.trace_add]
 have A:trace (br X Y*(X*br X Y))=trace (X*br X Y*br X Y):=Matrix.trace_mul_comm _ _
 have B:trace (br X Y*(br X Y*X))=trace (X*br X Y*br X Y):=by rw [←mul_assoc,Matrix.trace_mul_comm];simp only [Matrix.mul_assoc]
 rw [A,B];ring
lemma join_one_X_zero(X Y:Mat N R)(hX:trace X=0)(hY:trace Y=0):joinEight Y X (br X Y) 1 X=0:=by
 have A:trace (br X Y*X)=0:=by simpa only [pow_one] using pow_comm_trace_zero X Y 1
 have B:trace (X*br X Y)=0:=by rw [Matrix.trace_mul_comm];exact A
 simp [joinEight,hX,hY,A,B,trace_br_zero,br_trace_right,trace_xyx_br]
lemma join_X_one_zero(X Y:Mat N R)(hX:trace X=0)(hY:trace Y=0):joinEight Y X (br X Y) X 1=0:=by
 have A:trace (br X Y*X)=0:=by simpa only [pow_one] using pow_comm_trace_zero X Y 1
 have B:trace (X*br X Y)=0:=by rw [Matrix.trace_mul_comm];exact A
 have C:trace (Y*br X Y)=0:=by rw [Matrix.trace_mul_comm];exact br_trace_right X Y
 simp [joinEight,hX,hY,A,B,C,trace_br_zero,br_trace_right,trace_br_xyx]
lemma join_empty_pair(X Y:Mat N R)(hY:trace Y=0):joinEight (X^2) Y (br X Y) 1 1=
 2*(N:R)*trace (X*br X Y*br X Y):=by
 have C:trace (Y*br X Y)=0:=by rw [Matrix.trace_mul_comm];exact br_trace_right X Y
 simp only [joinEight,Matrix.mul_one,Matrix.one_mul,Matrix.trace_one,Fintype.card_fin,hY,trace_br_zero,br_trace_right,C,zero_mul,mul_zero,sub_zero,add_zero]
 have E:trace (X^2*Y*br X Y)=trace (br X Y*X^2*Y):=by rw [Matrix.trace_mul_comm (X^2*Y) (br X Y)];simp only [Matrix.mul_assoc]
 rw [E]
 have T:trace (br X Y*br (X^2) Y)=trace (br X Y*X^2*Y)-trace (br X Y*Y*X^2):=by
   rw [show br (X^2) Y=X^2*Y-Y*X^2 by rfl,mul_sub,Matrix.trace_sub];simp only [Matrix.mul_assoc]
 rw [trace_br_square] at T
 linear_combination (N:R)*T.symm
def length5Source(N:ℕ):Poly 2 N:=purePair N (0:Fin 2) 1 1 0
def length5Long(N:ℕ):Poly 2 N:=trace (S (N:=N) (0:Fin 2)*br (S 0) (S 1)*br (S 0) (S 1))
lemma l5_pair_quad(N:ℕ):purePairQuadratic (N:=N) (0:Fin 2) 1 1 0=2*length5Long N:=by
 have E:((S (N:=N) (1:Fin 2))^(0+1))=S 1:=pow_one _
 rw [purePairQuadratic,length5Long,E]
 exact trace_br_square (R:=Poly 2 N) (N:=N) (S (N:=N) (0:Fin 2)) (S 1)
lemma l5_pair_left(hN:0<N):purePairLeft (N:=N) (0:Fin 2) 1 1 0=0:=by
 unfold purePairLeft
 rw [show (1+1:ℕ)=2 by decide,Finset.sum_range_succ,Finset.sum_range_one]
 norm_num only [pow_zero,pow_one,Nat.reduceAdd,Nat.reduceSub]
 rw [join_one_X_zero _ _ (S_trace hN 0) (S_trace hN 1),join_X_one_zero _ _ (S_trace hN 0) (S_trace hN 1),add_zero]
lemma l5_pair_right(hN:0<N):purePairRight (N:=N) (0:Fin 2) 1 1 0=2*(N:Poly 2 N)*length5Long N:=by
 unfold purePairRight
 rw [show (0+1:ℕ)=1 by decide,Finset.sum_range_one]
 simpa only [pow_zero,Nat.sub_zero,length5Long] using join_empty_pair (S (N:=N) (0:Fin 2)) (S 1) (S_trace hN 1)
theorem actual_l5_source_D2(N:ℕ):D2 0 1 (length5Source N)= -24*length5Long N:=by
 rw [length5Source,actual_pure_pair_D2,l5_pair_quad];norm_num [purePairCharge,nsmul_eq_mul];ring
theorem actual_l5_source_D4(hN:0<N):D4 (length5Source N)=72*(N:Poly 2 N)*length5Long N:=by
 rw [length5Source,actual_pure_pair_D4,l5_pair_quad,l5_pair_left hN,l5_pair_right hN];norm_num [purePairCharge,nsmul_eq_mul];ring
#print axioms actual_l5_source_D2
#print axioms actual_l5_source_D4
end AdS5CFT4.Protected.TwoLoopBPS
