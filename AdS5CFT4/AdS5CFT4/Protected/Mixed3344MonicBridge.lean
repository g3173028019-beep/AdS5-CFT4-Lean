import AdS5CFT4.Protected.Mixed3344JordanPair

/-! Actual double-trace quartic contribution to the two-bridge 3×4
color tensor, followed by the true finite-rank monic projection.
Rank-one products are evaluated on the original trace-free matrix
rather than assuming a one-dimensional invariant tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open AdS5CFT4.Protected.OneBridge (spoCoefficient rank_sum_ne)
variable {N:ℕ}

lemma projected_rank_one(A B C:M N)(hB:trace B=0)(hC:trace C=0):
 trace (projected A*vecMulVec (flat C) (flat Bᵀ))=cubic A B C:=by
 rw [mul_vecMulVec,actual_projected A C hC,trace_vecMulVec,dotProduct_comm,trace_dot]
 simp only [centeredMatrix,mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,smul_eq_mul,hB,mul_zero,sub_zero]
 rw [trace_mul_comm]
 change cubic A C B=cubic A B C
 rw [cyclic_cubic A C B,symmetric_cubic C B A,←cyclic_cubic A B C]

lemma projected_double(hN:N≠0)(A B C:M N)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 trace (projected A*doubleJ B C)=(2/3:ℂ)*cubic A B C:=by
 simp only [doubleJ,Matrix.mul_smul,mul_add,trace_smul,trace_add,smul_eq_mul,mul_one]
 rw [trace_projected_zero hN A hA,projected_rank_one A B C hB hC,projected_rank_one A C B hC hB]
 have H:cubic A C B=cubic A B C:=by rw [cyclic_cubic A C B,symmetric_cubic C B A,←cyclic_cubic A B C]
 rw [H];ring

def monicBridge(N:ℕ):ℂ:=(N:ℂ)*((N:ℂ)^2-9)/(3*((N:ℂ)^2+1))

theorem projected_monic(hN:N≠0)(A B C:M N)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 trace (projected A*spoJ B C)=monicBridge N*cubic A B C:=by
 simp only [spoJ,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
 rw [projected_quartic hN A B C hA hB hC,projected_double hN A B C hA hB hC,monicBridge,spoCoefficient]
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 field_simp [H,rank_sum_ne N];ring

/-- Both endpoint pairs are symmetric, as literal quartic forms, including
the fully measured double-trace subtraction. -/
lemma spoValue_swap12(B C X Y:M N):spoValue B C X Y=spoValue C B X Y:=by
 have Q:quarticJ B C=quarticJ C B:=by
  unfold quarticJ
  rw [show jprod B C=jprod C B by simp [jprod,add_comm],add_comm (crossJ B C)]
 have L:doubleJ B C=doubleJ C B:=by
  unfold doubleJ
  rw [trace_mul_comm B C]
  congr 1
  abel
 rw [←spo_action B C X Y,←spo_action C B X Y,spoJ,spoJ,Q,L]

lemma spoValue_swap34(B C X Y:M N):spoValue B C X Y=spoValue B C Y X:=by
 unfold spoValue quarticValue doubleValue
 rw [trace_mul_comm Y X]
 ring

lemma raw_two_two_placement(B X:M N):
 trace (B*B*X*X)+trace (B*X*B*X)+trace (B*X*X*B)+trace (X*B*B*X)+trace (X*B*X*B)+trace (X*X*B*B)=6*quarticValue B B X X:=by
 have rot(A B C D:M N):trace (A*B*C*D)=trace (B*C*D*A):=by
  rw [show A*B*C*D=A*(B*C*D) by noncomm_ring,trace_mul_comm]
 have H:trace (B*X*X*B)=trace (B*B*X*X):=by rw [rot B X X B,rot X X B B,rot X B B X]
 rw [rot X B B X,rot X B X B,rot X X B B,rot X B B X,H]
 unfold quarticValue;rw [H];ring

lemma double_two_two_placement(B X:M N):
 2*trace (B*B)*trace (X*X)+4*(trace (B*X))^2=6*doubleValue B B X X:=by
 unfold doubleValue;ring

#print axioms projected_monic
#print axioms spoValue_swap12
#print axioms spoValue_swap34
#print axioms raw_two_two_placement
end AdS5CFT4.Protected.CubicColor
