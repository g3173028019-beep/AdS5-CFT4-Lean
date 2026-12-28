import AdS5CFT4.Perturbative.DoubleBoxCubicColor
import AdS5CFT4.Perturbative.SudakovStructureChords
/-! The triangle-sharing Jacobi partner is NOT a zero color graph
merely because its N=4 kinematic numerator vanishes in the standard
two-loop representation. Reduce the real three-vertex triangle
subgraph to N/2 times its single cubic vertex, using the exact
adjoint insertion, generator basis embedding, and trace. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxColor
open Matrix Finset AdS5CFT4.Perturbative.AdjointBox
open AdS5CFT4.Perturbative.QuarticAdjoint AdS5CFT4.Perturbative.ThermalHard
open AdS5CFT4.Perturbative.SudakovColor
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem actual_three_adjoint (A B C:M N) (a:A.trace=0)(b:B.trace=0)(c:C.trace=0):
    (insertion A*insertion B*insertion C).trace=
      (N:ℂ)*(A*bracket B C).trace:=by
  unfold insertion bracket
  simp only [sub_mul,mul_sub,Matrix.trace_sub,lr_mul,lr_trace,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_one,Fintype.card_fin,a,b,c,
    mul_zero,zero_mul,sub_zero,zero_sub]
  rw [←Matrix.mul_assoc C B A,Matrix.trace_mul_comm (C*B) A]
  simp only [Matrix.mul_assoc]
  ring

theorem actual_three_index (h:0<N) (B:TraceBasis N ι) (A X Y:M N):
    (insertion A*insertion X*insertion Y).trace=
      (indexAdj B A*indexAdj B X*indexAdj B Y).trace:=by
  have H(Z:M N):insertion Z=embedMat B (indexAdj B Z):=actual_adjoint_factor h B Z
  simp only [H,embedMat_mul,embedMat_trace]

theorem triangle_trace (h:0<N) (B:TraceBasis N ι) (e v b:ι):
    (vertex B e*vertex B v*vertex B b).trace=
      (N:ℂ)/2*structConst B e v b:=by
  have H:=actual_three_index h B (B.T e) (B.T v) (B.T b)
  rw [actual_three_adjoint _ _ _ (B.traceless e) (B.traceless v) (B.traceless b)] at H
  simp only [indexAdj_generator,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_smul,smul_eq_mul] at H
  have J:(-Complex.I)*(-Complex.I)*(-Complex.I)=Complex.I:=by
    linear_combination -Complex.I*Complex.I_sq
  have E:Complex.I*(vertex B e*vertex B v*vertex B b).trace=
      (N:ℂ)*(B.T e*bracket (B.T v) (B.T b)).trace:=by
    rw [H]
    linear_combination -(vertex B e*vertex B v*vertex B b).trace*J
  unfold structConst
  linear_combination -Complex.I*E+
    (vertex B e*vertex B v*vertex B b).trace*Complex.I_sq

theorem literal_triangle (h:0<N) (B:TraceBasis N ι) (e v b:ι):
    (∑ x:ι,∑ u:ι,∑ y:ι,structConst B e x y*
       structConst B b x u*structConst B u y v)=
      (N:ℂ)/2*structConst B e v b:=by
  rw [←triangle_trace h B]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul,vertex]
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro y _
  rw [cyclic_struct B e x y,cyclic_struct B b x u,
    anti_bc B u v y,cyclic_struct B u v y,cyclic_struct B v y u]
  -- Reverse the remaining pair at b, hence the two minus signs cancel.
  rw [cyclic_struct B x u b,anti_bc B u x b]
  ring

end AdS5CFT4.Perturbative.DoubleBoxColor
#print axioms AdS5CFT4.Perturbative.DoubleBoxColor.actual_three_adjoint
#print axioms AdS5CFT4.Perturbative.DoubleBoxColor.literal_triangle
