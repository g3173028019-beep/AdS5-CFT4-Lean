import AdS5CFT4.Perturbative.SudakovStructureChords

/-! Close the actual source Eq.(2.8) scalar color
contractions and divide by the tree singlet color sum.
This proves exact finite N³ dependence for any linear
combination of the three source color structures;
the reduction of all physical three-loop graphs to
those structures is the stated Lie/graph input, not
an assumption about their momentum integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SudakovColor
open Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.ThermalHard
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem trace_six_literal (A B C D E F:Matrix ι ι ℂ):
    (A*B*C*D*E*F).trace=
      ∑a:ι,∑f:ι,∑e:ι,∑d:ι,∑c:ι,∑b:ι,A a b*B b c*C c d*D d e*E e f*F f a:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]

theorem source_A_literal (B:TraceBasis N ι):
    sourceA B=∑g:ι,∑h:ι,∑i:ι,∑a:ι,∑f:ι,∑e:ι,∑d:ι,∑c:ι,∑b:ι,
      structConst B a b g*structConst B b c g*structConst B c d h*
      structConst B e d i*structConst B e f i*structConst B f a h:=by
  simp only [sourceA,trace_six_literal,vertex,Matrix.transpose_apply]

theorem source_B_literal (B:TraceBasis N ι):
    sourceB B=∑g:ι,∑h:ι,∑i:ι,∑a:ι,∑f:ι,∑e:ι,∑d:ι,∑c:ι,∑b:ι,
      structConst B a b g*structConst B b c h*structConst B c d g*
      structConst B d e i*structConst B f e i*structConst B a f h:=by
  simp only [sourceB,trace_six_literal,vertex,Matrix.transpose_apply]

theorem source_C_literal (B:TraceBasis N ι):
    sourceC B=∑g:ι,∑h:ι,∑i:ι,∑a:ι,∑f:ι,∑e:ι,∑d:ι,∑c:ι,∑b:ι,
      structConst B a b g*structConst B b c h*structConst B c d i*
      structConst B d e g*structConst B f e h*structConst B a f i:=by
  simp only [sourceC,trace_six_literal,vertex,Matrix.transpose_apply]

/-- In the color conventions of source Eq.(2.7), the
tree color sum is the actual cardinality of traceless
adjoint directions, not N². -/
theorem source_three_loop_exact_color (h:1 < N)(B:TraceBasis N ι)(x y z:ℂ):
    (x*sourceA B+y*sourceB B+z*sourceC B)/(Fintype.card ι:ℂ)=
      (N:ℂ)^3*(x-y/2):=by
  have P:0 < N:=by omega
  rw [source_A_actual P B,source_B_actual P B,source_C_actual P B,actual_basis_card P B]
  have Q:(N:ℂ)^2-1≠0:=by
    have E:(1:ℝ)<N:=by exact_mod_cast h
    have W:(N:ℝ)^2-1≠0:=by nlinarith
    exact_mod_cast W
  field_simp [Q]
  <;>ring

#print axioms source_A_literal
#print axioms source_B_literal
#print axioms source_C_literal
#print axioms source_three_loop_exact_color
end AdS5CFT4.Perturbative.SudakovColor
