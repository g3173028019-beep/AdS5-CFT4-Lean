import AdS5CFT4.Protected.CubicColorJordanEntries

/-! Original centered three-matrix trace polynomial: cubic D components
are exactly its multilinear tensor, with no assumption on an abstract
orthonormal adjoint basis. Literal two-plus-one and fully split trace
placements give the respective factors 3 and 6 at a cubic vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
variable {N:ℕ}

def centerL(N:ℕ):M N→ₗ[ℂ]M N where
 toFun:=centeredMatrix
 map_add' A B:=by
  simp only [centeredMatrix,trace_add,mul_add,add_smul];abel
 map_smul' a A:=by
  simp only [centeredMatrix,trace_smul,RingHom.id_apply,smul_eq_mul,smul_sub,smul_smul]
  congr 1;ring

lemma actual_color_expansion(A:M N):centeredMatrix A=∑i:I N,A i.1 i.2•T i:=by
 have E:(∑i:I N,A i.1 i.2•unit i)=A:=by
  rw [Fintype.sum_prod_type]
  simp only [unit,smul_single,smul_eq_mul,mul_one]
  exact Matrix.sum_sum_single A
 have H:=congrArg (centerL N) E
 rw [map_sum] at H
 simp only [map_smul] at H
 exact H.symm

def cubicL(B C:M N):M N→ₗ[ℂ]ℂ where
 toFun:=fun A=>cubic A B C
 map_add' A A':=by
  simp only [cubic,jprod,add_mul,mul_add,smul_add,Matrix.smul_mul,trace_smul,trace_add,smul_eq_mul]
  ring
 map_smul' r A:=by
  simp only [cubic,jprod,Matrix.smul_mul,Matrix.mul_smul,←smul_add,smul_smul,trace_smul,RingHom.id_apply,smul_eq_mul]
  ring

lemma cubic_sum_first{ι:Type*}[Fintype ι](f:ι→M N)(B C:M N):
 cubic (∑i,f i) B C=∑i,cubic (f i) B C:=map_sum (cubicL B C) _ _
lemma cubic_smul_first(a:ℂ)(A B C:M N):cubic (a•A) B C=a*cubic A B C:=(cubicL B C).map_smul a A

lemma cubic_sum_second{ι:Type*}[Fintype ι](A:M N)(f:ι→M N)(C:M N):
 cubic A (∑i,f i) C=∑i,cubic A (f i) C:=by
 rw [symmetric_cubic,cubic_sum_first]
 apply sum_congr rfl;intro i hi;exact symmetric_cubic _ _ _
lemma cubic_sum_third{ι:Type*}[Fintype ι](A B:M N)(f:ι→M N):
 cubic A B (∑i,f i)=∑i,cubic A B (f i):=by
 rw [cyclic_cubic,cubic_sum_second]
 apply sum_congr rfl;intro i hi;exact (cyclic_cubic _ _ _).symm
lemma cubic_smul_second(a:ℂ)(A B C:M N):cubic A (a•B) C=a*cubic A B C:=by
 rw [symmetric_cubic,cubic_smul_first,symmetric_cubic B A C]
lemma cubic_smul_third(a:ℂ)(A B C:M N):cubic A B (a•C)=a*cubic A B C:=by
 rw [cyclic_cubic,cubic_smul_second,←cyclic_cubic A B C]

/-- The literal coefficient tensor of the original three centered matrices. -/
theorem actual_cubic_tensor(A B C:M N):
 cubic (centeredMatrix A) (centeredMatrix B) (centeredMatrix C)=
 ∑i:I N,∑j:I N,∑k:I N,A i.1 i.2*B j.1 j.2*C k.1 k.2*D i j k:=by
 rw [actual_color_expansion A,actual_color_expansion B,actual_color_expansion C]
 simp_rw [cubic_sum_first,cubic_sum_second,cubic_sum_third,cubic_smul_first,cubic_smul_second,cubic_smul_third]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 apply sum_congr rfl;intro k hk
 unfold D;ring

lemma actual_two_one_placements(A B:M N):
 trace (A*B*B)+trace (B*A*B)+trace (B*B*A)=3*cubic A B B:=by
 rw [←trace_mul_cycle B A B,←trace_mul_cycle A B B]
 simp [cubic,jprod,Matrix.smul_mul,add_mul,trace_smul,trace_add,smul_eq_mul,←trace_mul_cycle A B B]
 ring

lemma actual_three_distinct_placements(A B C:M N):
 trace (A*B*C)+trace (A*C*B)+trace (B*A*C)+trace (B*C*A)+trace (C*A*B)+trace (C*B*A)=6*cubic A B C:=by
 rw [trace_mul_cycle A C B,trace_mul_cycle B C A,←trace_mul_cycle A B C,trace_mul_cycle C B A,trace_mul_cycle A C B]
 simp only [cubic,jprod,Matrix.smul_mul,add_mul,trace_smul,trace_add,smul_eq_mul]
 ring

#print axioms actual_cubic_tensor
#print axioms actual_two_one_placements
#print axioms actual_three_distinct_placements
end AdS5CFT4.Protected.CubicColor
