import AdS5CFT4.Protected.SO6SingletCutCompleteness
/-! Finite-color same-flavor Hessian contraction of the second
original scalar vertex, including both trace splitting and joining.
Unit completeness is the original full color basis. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma unit_trace_sew(V W:PM ι):
 (∑a:ι,∑c:ι,((unit a c:PM ι)*V*unit c a*W).trace)=V.trace*W.trace:=by
 simp_rw [pair_unit_trace]
 unfold Matrix.trace Matrix.diag
 rw [Finset.sum_comm]
 simp_rw [←Finset.mul_sum]
 rw [←Finset.sum_mul]

def mixSew (Q V W:PM ι):P ι:=
 2*(Q*V).trace*(Q*W).trace-(Q*V*Q).trace*W.trace-V.trace*(Q*W*Q).trace

lemma mixSew_symm(Q V W:PM ι):mixSew Q V W=mixSew Q W V:=by
 unfold mixSew
 ring

lemma trace_cyc4 (X Y Z W:PM ι):
 (X*Y*Z*W).trace=(Y*Z*W*X).trace:=by
 rw [show X*Y*Z*W=X*(Y*Z*W) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]

lemma commutator_insert_pair(Q V W:PM ι)(a c:ι):
 (bracket (unit a c) Q*V*bracket (unit c a) Q*W).trace=
 ((unit a c:PM ι)*(Q*V)*unit c a*(Q*W)).trace-
 ((unit a c:PM ι)*(Q*V*Q)*unit c a*W).trace-
 ((unit a c:PM ι)*V*unit c a*(Q*W*Q)).trace+
 ((unit a c:PM ι)*(V*Q)*unit c a*(W*Q)).trace:=by
 simp only [bracket,sub_mul,mul_sub,Matrix.trace_sub]
 -- two terms start in Q; cycle this first Q to the right.
 have H(X:PM ι):(Q*X).trace=(X*Q).trace:=Matrix.trace_mul_comm Q X
 simp only [Matrix.mul_assoc]
 rw [H (unit a c*(V*(unit c a*(Q*W)))),
     H (unit a c*(V*(Q*(unit c a*W))))]
 simp only [Matrix.mul_assoc]
 ring

lemma mixed_unit_sew(Q V W:PM ι):
 (∑a:ι,∑c:ι,(bracket (unit a c) Q*V*bracket (unit c a) Q*W).trace)=mixSew Q V W:=by
 simp_rw [commutator_insert_pair,Finset.sum_add_distrib,Finset.sum_sub_distrib,unit_trace_sew]
 rw [Matrix.trace_mul_comm V Q,Matrix.trace_mul_comm W Q]
 unfold mixSew
 ring

lemma marked_double_insert(b s t:F)(U V P₀ W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,∑l:ι,U i j*V k l*twoMarks b b s t l k j i P₀ W)=
 if b=s∧b=t then (U*P₀*V*W).trace+(U*W*V*P₀).trace else 0:=by
 unfold twoMarks
 by_cases A:b=s <;> by_cases B:b=t <;> simp only [mark,A,B,and_self,true_and,
   false_and,and_false,ite_true,ite_false,zero_mul,mul_zero,Matrix.trace_zero,
   zero_add,add_zero,mul_add,Finset.sum_add_distrib,Finset.sum_const_zero]
 all_goals first | (have J:s≠t:=fun H=>B (A.trans H); simp [J]) | (have J:t≠s:=fun H=>A (B.trans H); simp [J]) | skip
 have C:s=t:=A.symm.trans B
 simp only [C,ite_true]
 have E(i j k l:ι):((unit k l:PM ι)*P₀*unit i j*W).trace=
   ((unit i j:PM ι)*W*unit k l*P₀).trace:=by
   calc
    _ = (((unit k l:PM ι)*P₀)*(unit i j*W)).trace :=
      congrArg Matrix.trace (Matrix.mul_assoc ((unit k l:PM ι)*P₀) (unit i j) W)
    _ = (((unit i j:PM ι)*W)*(unit k l*P₀)).trace := Matrix.trace_mul_comm _ _
    _ = _ := congrArg Matrix.trace (Matrix.mul_assoc ((unit i j:PM ι)*W) (unit k l) P₀).symm

 have S:(∑i:ι,∑j:ι,∑k:ι,∑l:ι,U i j*V k l*((unit k l:PM ι)*P₀*unit i j*W).trace)=
   ∑i:ι,∑j:ι,∑k:ι,∑l:ι,U i j*V k l*((unit i j:PM ι)*W*unit k l*P₀).trace:=by
   apply Finset.sum_congr rfl;intro i _
   apply Finset.sum_congr rfl;intro j _
   apply Finset.sum_congr rfl;intro k _
   apply Finset.sum_congr rfl;intro l _
   rw [E i j k l]
 rw [S,four_unit_trace U V P₀ W,four_unit_trace U V W P₀]
 ring

#print axioms mixed_unit_sew
#print axioms marked_double_insert
end AdS5CFT4.Protected.SixSinglet
