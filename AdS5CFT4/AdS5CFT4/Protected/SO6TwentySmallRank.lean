import AdS5CFT4.Protected.SO6SingletSmallRankWitness
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset
variable {n:ℕ}
def a20(X:Fields n)(s:Fin 6):ℂ:=∑t,(X s*X s*X t*X t).trace
def b20(X:Fields n)(s:Fin 6):ℂ:=∑t,(X s*X t*X s*X t).trace
def c20(X:Fields n)(s:Fin 6):ℂ:=∑t,(X s*X s).trace*(X t*X t).trace
def e20(X:Fields n)(s:Fin 6):ℂ:=∑t,(X s*X t).trace^2
def twA(X:Fields n):ℂ:=a20 X 0-a20 X 1
def twB(X:Fields n):ℂ:=b20 X 0-b20 X 1
def twC(X:Fields n):ℂ:=c20 X 0-c20 X 1
def twE(X:Fields n):ℂ:=e20 X 0-e20 X 1
lemma part_rank2_20(X:Fields 2)(hx:∀s,(X s).trace=0)(s:Fin 6):a20 X s=c20 X s/2∧b20 X s=e20 X s-c20 X s/2:=by
 unfold a20 b20 c20 e20
 constructor
 · simp_rw [rank2_block _ _ (hx _) (hx _),←sum_div]
 · simp_rw [rank2_alternating _ _ (hx _) (hx _),sum_sub_distrib,←sum_div]
lemma part_rank3_20(X:Fields 3)(hx:∀s,(X s).trace=0)(s:Fin 6):4*a20 X s+2*b20 X s=c20 X s+2*e20 X s:=by
 unfold a20 b20 c20 e20
 simp_rw [mul_sum,←sum_add_distrib,rank3_polarized _ _ (hx _) (hx _)]
theorem tw_rank2(X:Fields 2)(hx:∀s,(X s).trace=0):twA X=twC X/2∧twB X=twE X-twC X/2:=by
 unfold twA twB twC twE
 constructor
 · rw [(part_rank2_20 X hx 0).1,(part_rank2_20 X hx 1).1];ring
 · rw [(part_rank2_20 X hx 0).2,(part_rank2_20 X hx 1).2];ring
theorem tw_rank3(X:Fields 3)(hx:∀s,(X s).trace=0):4*twA X+2*twB X=twC X+2*twE X:=by
 unfold twA twB twC twE
 linear_combination part_rank3_20 X hx 0-part_rank3_20 X hx 1
def test20(X Y:M n):Fields n:=fun s=>if s=0 then X else if s=2 then Y else 0
lemma test20_trace(X Y:M n)(hx:X.trace=0)(hy:Y.trace=0):∀s,(test20 X Y s).trace=0:=by
 intro s;unfold test20;split_ifs <;>simp [hx,hy]
lemma tw_wit21:twC (test20 x2 0)=4∧twE (test20 x2 0)=4:=by
 constructor <;> simp only [twC,twE,c20,e20,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> norm_num [test20,x2]
lemma tw_wit22:twC (test20 x2 y2)=8∧twE (test20 x2 y2)=4:=by
 constructor <;> simp only [twC,twE,c20,e20,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> norm_num [test20,x2,y2]
set_option maxHeartbeats 600000 in
lemma tw_wit31:twA (test20 x3 0)=2∧twC (test20 x3 0)=4∧twE (test20 x3 0)=4:=by
 refine ⟨?_,?_,?_⟩ <;> simp only [twA,twC,twE,a20,c20,e20,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> norm_num [test20,x3]
set_option maxHeartbeats 600000 in
lemma tw_wit32:twA (test20 x3 y3)=4∧twC (test20 x3 y3)=16∧twE (test20 x3 y3)=4:=by
 refine ⟨?_,?_,?_⟩ <;> simp only [twA,twC,twE,a20,c20,e20,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> norm_num [test20,x3,y3]
set_option maxHeartbeats 600000 in
lemma tw_wit33:twA (test20 x3 z3)=3∧twC (test20 x3 z3)=8∧twE (test20 x3 z3)=4:=by
 refine ⟨?_,?_,?_⟩ <;> simp only [twA,twC,twE,a20,c20,e20,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> norm_num [test20,x3,z3]
theorem tw_independent2(c e:ℂ)(H:∀X:Fields 2,(∀s,(X s).trace=0)→c*twC X+e*twE X=0):c=0∧e=0:=by
 have P:=H (test20 x2 0) (test20_trace _ _ trace_x2 (by simp))
 have Q:=H (test20 x2 y2) (test20_trace _ _ trace_x2 trace_y2)
 rw [tw_wit21.1,tw_wit21.2] at P
 rw [tw_wit22.1,tw_wit22.2] at Q
 constructor
 · linear_combination (1/4:ℂ)*Q-(1/4:ℂ)*P
 · linear_combination (1/2:ℂ)*P-(1/4:ℂ)*Q
theorem tw_independent3(a c e:ℂ)(H:∀X:Fields 3,(∀s,(X s).trace=0)→a*twA X+c*twC X+e*twE X=0):a=0∧c=0∧e=0:=by
 have P:=H (test20 x3 0) (test20_trace _ _ trace_x3 (by simp))
 have Q:=H (test20 x3 y3) (test20_trace _ _ trace_x3 trace_y3)
 have R:=H (test20 x3 z3) (test20_trace _ _ trace_x3 trace_z3)
 rw [tw_wit31.1,tw_wit31.2.1,tw_wit31.2.2] at P
 rw [tw_wit32.1,tw_wit32.2.1,tw_wit32.2.2] at Q
 rw [tw_wit33.1,tw_wit33.2.1,tw_wit33.2.2] at R
 refine ⟨?_,?_,?_⟩
 · linear_combination -2*P-Q+3*R
 · linear_combination (1/4:ℂ)*P+(1/4:ℂ)*Q-(1/2:ℂ)*R
 · linear_combination P+(1/4:ℂ)*Q-R
#print axioms tw_rank2
#print axioms tw_rank3
#print axioms tw_independent2
#print axioms tw_independent3
end AdS5CFT4.Protected.SixSinglet.SmallRank
