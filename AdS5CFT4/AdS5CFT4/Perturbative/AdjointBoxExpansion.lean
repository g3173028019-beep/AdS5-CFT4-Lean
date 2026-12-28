import AdS5CFT4.Perturbative.AdjointBoxColor

noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Matrix
open scoped BigOperators
set_option maxHeartbeats 150000
variable {N : ℕ}

theorem actual_box_color (A B C D : M N)
    (a : A.trace=0) (b : B.trace=0) (c : C.trace=0) (d : D.trace=0) :
    loop A B C D=N*single A B C D+2*double A B C D := by
  simp only [loop,insertion,sub_mul,mul_sub,Matrix.trace_sub,lr_mul,
    Matrix.mul_one,Matrix.one_mul,lr_trace,
    Matrix.trace_one,Fintype.card_fin,a,b,c,d,
    zero_mul,mul_zero,sub_zero,zero_sub,sub_neg_eq_add]
  have AB := Matrix.trace_mul_comm A B
  have AC := Matrix.trace_mul_comm A C
  have AD := Matrix.trace_mul_comm A D
  have BC := Matrix.trace_mul_comm B C
  have BD := Matrix.trace_mul_comm B D
  have CD := Matrix.trace_mul_comm C D
  simp only [AB,AC,AD,BC,BD,CD, single,double,Matrix.mul_assoc]
  ring

#print axioms actual_box_color
end AdS5CFT4.Perturbative.AdjointBox
