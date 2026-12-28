import AdS5CFT4.Protected.SO6SingletTraceHessian
/-! Actual finite color matrix-unit contraction for the two arcs of
a cyclic trace Hessian. The original units are not projected to the
traceless sector until after the full vertex has acted. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma pair_unit_trace (V W:PM ι)(a b c d:ι):
 ((unit a b:PM ι)*V*unit c d*W).trace=V b c*W d a:=by
 simp [unit,Matrix.single_mul_mul_single,Matrix.trace_single_mul]

lemma triple_unit_forward (C V W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,C j i*((unit k i:PM ι)*V*unit j k*W).trace)
   =(C*V).trace*W.trace:=by
 simp only [pair_unit_trace,←mul_assoc,←Finset.mul_sum]
 simp only [←Finset.sum_mul]
 unfold Matrix.trace Matrix.diag
 simp only [Matrix.mul_apply]
 rw [Finset.sum_comm (s:=univ) (t:=univ)]

lemma triple_unit_backward (C V W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,C j i*((unit j k:PM ι)*V*unit k i*W).trace)
   =V.trace*(C*W).trace:=by
 simp only [pair_unit_trace]
 have L (i j k:ι):C j i*(V k k*W i j)=(C j i*W i j)*V k k:=by ring
 simp_rw [L,←Finset.mul_sum,←Finset.sum_mul]
 unfold Matrix.trace Matrix.diag
 simp only [Matrix.mul_apply]
 rw [Finset.sum_comm (s:=univ) (t:=univ),mul_comm]

lemma four_unit_trace (U V Z W:PM ι):
 (∑i:ι,∑j:ι,∑k:ι,∑l:ι,U i j*V k l*
    ((unit i j:PM ι)*Z*unit k l*W).trace)
  =(U*Z*V*W).trace:=by
 simp_rw [pair_unit_trace]
 simp only [Matrix.mul_assoc]
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
 simp_rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro l _
 ring

#print axioms triple_unit_forward
#print axioms four_unit_trace
end AdS5CFT4.Protected.SixSinglet
