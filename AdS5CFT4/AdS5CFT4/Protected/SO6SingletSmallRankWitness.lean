import AdS5CFT4.Protected.SO6SingletSmallRankFields
/-! Actual non-diagonal as well as diagonal traceless field
evaluations prove no further scalar trace relation survives.
No determinant of an abstract Gram is used for this step. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset
variable {n:ℕ}

def test(X Y:M n):Fields n:=fun s=>if s=0 then X else if s=1 then Y else 0
lemma test_trace(X Y:M n)(hx:X.trace=0)(hy:Y.trace=0):
 ∀s,(test X Y s).trace=0:=by
 intro s;unfold test;split_ifs <;>simp [hx,hy]

def x2:M 2:=!![1,0;0,-1]
def y2:M 2:=!![0,1;1,0]
def x3:M 3:=!![1,0,0;0,-1,0;0,0,0]
def y3:M 3:=!![1,0,0;0,1,0;0,0,-2]
def z3:M 3:=!![0,0,0;0,0,1;0,1,0]

lemma trace_x2:x2.trace=0:=by norm_num [x2,Matrix.trace,Fin.sum_univ_succ]
lemma trace_y2:y2.trace=0:=by norm_num [y2,Matrix.trace,Fin.sum_univ_succ]
lemma trace_x3:x3.trace=0:=by norm_num [x3,Matrix.trace,Fin.sum_univ_succ]
lemma trace_y3:y3.trace=0:=by norm_num [y3,Matrix.trace,Fin.sum_univ_succ]
lemma trace_z3:z3.trace=0:=by norm_num [z3,Matrix.trace,Fin.sum_univ_succ]

lemma witness21:C2 (test x2 0)=4 ∧ E (test x2 0)=4:=by
 constructor <;>
  simp only [C2,E,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
  norm_num [test,x2]
lemma witness22:C2 (test x2 y2)=16 ∧ E (test x2 y2)=8:=by
 constructor <;>
  simp only [C2,E,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
  norm_num [test,x2,y2]

set_option maxHeartbeats 600000 in
lemma witness31:A (test x3 0)=2 ∧ C2 (test x3 0)=4 ∧ E (test x3 0)=4:=by
 refine ⟨?_,?_,?_⟩ <;>
  simp only [A,C2,E,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
  norm_num [test,x3]
set_option maxHeartbeats 600000 in
lemma witness32:A (test x3 y3)=24 ∧ C2 (test x3 y3)=64 ∧ E (test x3 y3)=40:=by
 refine ⟨?_,?_,?_⟩ <;>
  simp only [A,C2,E,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
  norm_num [test,x3,y3]
set_option maxHeartbeats 600000 in
lemma witness33:A (test x3 z3)=6 ∧ C2 (test x3 z3)=16 ∧ E (test x3 z3)=8:=by
 refine ⟨?_,?_,?_⟩ <;>
  simp only [A,C2,E,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
  norm_num [test,x3,z3]

theorem independent2(c e:ℂ)
 (H:∀X:Fields 2,(∀s,(X s).trace=0)→c*C2 X+e*E X=0):c=0∧e=0:=by
 have P:=H (test x2 0) (test_trace _ _ trace_x2 (by simp))
 have Q:=H (test x2 y2) (test_trace _ _ trace_x2 trace_y2)
 rw [witness21.1,witness21.2] at P
 rw [witness22.1,witness22.2] at Q
 constructor
 · linear_combination (1/8:ℂ)*Q-(1/4:ℂ)*P
 · linear_combination (1/2:ℂ)*P-(1/8:ℂ)*Q

theorem independent3(a c e:ℂ)
 (H:∀X:Fields 3,(∀s,(X s).trace=0)→a*A X+c*C2 X+e*E X=0):a=0∧c=0∧e=0:=by
 have P:=H (test x3 0) (test_trace _ _ trace_x3 (by simp))
 have Q:=H (test x3 y3) (test_trace _ _ trace_x3 trace_y3)
 have R:=H (test x3 z3) (test_trace _ _ trace_x3 trace_z3)
 rw [witness31.1,witness31.2.1,witness31.2.2] at P
 rw [witness32.1,witness32.2.1,witness32.2.2] at Q
 rw [witness33.1,witness33.2.1,witness33.2.2] at R
 refine ⟨?_,?_,?_⟩
 · linear_combination 2*P-(1/2:ℂ)*Q+(3/2:ℂ)*R
 · linear_combination (-3/4:ℂ)*P+(1/8:ℂ)*Q-(1/4:ℂ)*R
 · linear_combination (1/8:ℂ)*Q-(1/2:ℂ)*R
#print axioms independent2
#print axioms independent3
end AdS5CFT4.Protected.SixSinglet.SmallRank
