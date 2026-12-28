import AdS5CFT4.SUSY.ProjectiveCasimirHighest

/-! Actual projected matrix-unit bracket. The two projection shifts
are indispensable: one must not assume an extension to gl(4|4). -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open Matrix BigOperators SharedGrading
def T(i j:I):Mat:=proj (unit i j)
def b(i j:I):ℂ:=if i=j then sign i/4 else 0
def delta(i j:I):ℂ:=if i=j then 1 else 0
def eps(a k i j:I):ℂ:=if unitParity a k && unitParity i j then -1 else 1
def gap(i j:I):ℂ:=evenIndicator i-evenIndicator j
lemma T_def(i j:I):T i j=unit i j-b i j • evenId:=by
 unfold T proj b;rw [trace_unit];split <;>simp
lemma T_same(i:I):T i i=D i:=rfl
lemma T_other(i j:I)(h:i≠j):T i j=unit i j:=proj_unit i j h
lemma eps_reverse(a k i j:I):eps a k j i=eps a k i j:=by
 unfold eps unitParity;cases odd i <;>cases odd j <;>rfl
lemma eps_sq(a k i j:I):eps a k i j*eps a k i j=1:=by
 unfold eps;split <;>ring
lemma eps_right_diag(a k i:I):eps a k i i=1:=by
 unfold eps unitParity;cases odd i <;>simp
lemma eps_left_diag(a i j:I):eps a a i j=1:=by
 unfold eps unitParity;cases odd a <;>simp
lemma eps_cancel(a k i:I):sign a*eps a k i a=sign k*eps a k i k:=by
 unfold sign eps unitParity;cases odd a <;>cases odd k <;>cases odd i <;>norm_num
lemma unit_product(a k i j:I):unit a k*unit i j=delta k i • unit a j:=by
 by_cases h:k=i
 · subst i;simp [unit,delta]
 · simp [unit,delta,h]
lemma even_left(i j:I):evenId*unit i j=evenIndicator i • unit i j:=by
 ext x y
 by_cases hx:i=x <;>by_cases hy:j=y <;>simp [evenId,unit,Matrix.diagonal_mul,Matrix.single,hx,hy]
lemma even_right(i j:I):unit i j*evenId=evenIndicator j • unit i j:=by
 ext x y
 by_cases hx:i=x <;>by_cases hy:j=y <;>simp [evenId,unit,Matrix.mul_diagonal,Matrix.single,hx,hy]
lemma raw_bracket(a k i j:I):
 superBracket (unitParity a k) (unitParity i j) (unit a k) (unit i j)=
 delta k i • unit a j-(eps a k i j*delta j a) • unit i k:=by
 unfold superBracket eps
 split <;>simp [unit_product,neg_smul] <;>abel
lemma raw_trace_zero(a k i j:I):
 supertrace (delta k i • unit a j-(eps a k i j*delta j a) • unit i k)=0:=by
 rw [trace_sub,trace_smul,trace_smul,trace_unit,trace_unit]
 by_cases h:k=i <;>by_cases h':j=a
 · subst i;subst j
   simp [delta]
   unfold eps unitParity sign;cases odd a <;>cases odd k <;>norm_num
 · simp [delta,h,h',Ne.symm h']
 · simp [delta,h,h',Ne.symm h]
 · simp [delta,h,h']
lemma raw_projected(a k i j:I):
 delta k i • unit a j-(eps a k i j*delta j a) • unit i k=
 delta k i • T a j-(eps a k i j*delta j a) • T i k:=by
 conv_lhs => rw [←project_if (raw_trace_zero a k i j)]
 change projLin (_-_) = _
 rw [map_sub,map_smul,map_smul];rfl

/-- Literal graded bracket on the projected lifts. -/
theorem projected_bracket(a k i j:I):
 superBracket (unitParity a k) (unitParity i j) (T a k) (T i j)=
 delta k i • T a j-(eps a k i j*delta j a) • T i k+
 (b i j*gap a k) • T a k-(b a k*gap i j) • T i j:=by
 by_cases h:a=k <;>by_cases h':i=j
 · subst k;subst j
   have H(x:I):unitParity x x=false:=by unfold unitParity;cases odd x <;>rfl
   simp only [H,superBracket,Bool.false_and,if_false,gap,sub_self,mul_zero,zero_smul,add_zero,sub_zero]
   by_cases h:a=i
   · subst i; simp [delta,eps_left_diag]
   · rw [T_def,T_def]
     simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,even_left,even_right,unit_product,delta,if_neg h,if_neg (Ne.symm h),zero_smul,smul_smul]
     simp [delta,h,Ne.symm h,eps_left_diag]
     module
 · subst k
   have H:unitParity a a=false:=by unfold unitParity;cases odd a <;>rfl
   have R:=raw_bracket a a i j
   rw [H] at R
   simp only [superBracket,Bool.false_and,if_false] at R
   rw [T_def a a,T_other i j h',H]
   simp only [superBracket,Bool.false_and,if_false,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,even_left,even_right,smul_smul,b,if_neg h',if_pos rfl,zero_mul,zero_smul,add_zero]
   rw [←raw_projected]
   rw [←R]
   simp only [Bool.false_eq_true,ite_false]
   unfold gap
   module
 · subst j
   have H:unitParity i i=false:=by unfold unitParity;cases odd i <;>rfl
   have R:=raw_bracket a k i i
   rw [H] at R
   simp only [superBracket,Bool.and_false,if_false] at R
   rw [T_other a k h,T_def i i,H]
   simp only [superBracket,Bool.and_false,if_false,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,even_left,even_right,smul_smul,b,if_neg h,if_pos rfl,zero_mul,zero_smul,sub_zero]
   rw [←raw_projected]
   rw [←R]
   simp only [Bool.false_eq_true,ite_false]
   unfold gap
   module
 · rw [T_other a k h,T_other i j h',raw_bracket,raw_projected]
   simp [b,h,h']
#print axioms projected_bracket
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
