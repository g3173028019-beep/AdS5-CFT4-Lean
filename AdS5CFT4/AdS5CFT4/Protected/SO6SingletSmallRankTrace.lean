import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
/-! Literal finite-color quartic trace identities on every
traceless 2×2 or 3×3 matrix, including the polarized rank-three
relation. No generic-rank basis assumption or Gram nullity is
used to insert these trace relations. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset

abbrev M(n:ℕ):=Matrix (Fin n) (Fin n) ℂ

lemma last2(X:M 2)(h:X.trace=0):X 1 1= -X 0 0:=by
 simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
 change X 0 0+X 1 1=0 at h
 linear_combination h

lemma last3(X:M 3)(h:X.trace=0):X 2 2= -X 0 0-X 1 1:=by
 simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
 change X 0 0+(X 1 1+X 2 2)=0 at h
 linear_combination h

theorem rank2_block(X Y:M 2)(hx:X.trace=0)(hy:Y.trace=0):
 (X*X*Y*Y).trace=(X*X).trace*(Y*Y).trace/2:=by
 have hX:=last2 X hx;have hY:=last2 Y hy
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 norm_num
 simp only [hX,hY]
 ring

theorem rank2_alternating(X Y:M 2)(hx:X.trace=0)(hy:Y.trace=0):
 (X*Y*X*Y).trace=(X*Y).trace^2-(X*X).trace*(Y*Y).trace/2:=by
 have hX:=last2 X hx;have hY:=last2 Y hy
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 norm_num
 simp only [hX,hY]
 ring

set_option maxHeartbeats 600000 in
theorem rank3_polarized(X Y:M 3)(hx:X.trace=0)(hy:Y.trace=0):
 4*(X*X*Y*Y).trace+2*(X*Y*X*Y).trace=
 (X*X).trace*(Y*Y).trace+2*(X*Y).trace^2:=by
 have hX:=last3 X hx;have hY:=last3 Y hy
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 norm_num
 simp only [hX,hY]
 ring

#print axioms rank2_block
#print axioms rank2_alternating
#print axioms rank3_polarized
end AdS5CFT4.Protected.SixSinglet.SmallRank
