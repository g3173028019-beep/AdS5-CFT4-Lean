import AdS5CFT4.Gauge.BackgroundColorTrace
/-! The pure gauge perturbative consistent anomaly has representation tensor
Tr_R(T_A{T_B,T_C}); the standard four-dimensional triangle/descent formula
and its overall normalization are physical input. We compute this tensor
from actual finite N adjoint insertions, for arbitrary matrix arguments.
No assumption of vanishing anomaly, no use of the separate global R anomaly,
and no proof of global/genuine nonperturbative gauge invariance. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.Perturbative.AdjointBox
variable {N:ℕ}
theorem adjoint_single_oriented_triangle(A B C:M N):trace (insertion A*insertion B*insertion C)=
    (N:ℂ)*(trace (A*B*C)-trace (C*B*A)):=by
  simp only [insertion,sub_mul,mul_sub,lr_mul,Matrix.trace_sub,lr_trace,mul_one,one_mul,Matrix.trace_one,
    Fintype.card_fin,Matrix.trace_mul_comm B A,Matrix.trace_mul_comm C B,Matrix.trace_mul_comm C A,mul_assoc]
  ring

def consistentColor(A B C:M N):ℂ:=
  trace (insertion A*(insertion B*insertion C+insertion C*insertion B))
theorem gauge_triangle_zero(A B C:M N):consistentColor A B C=0:=by
  unfold consistentColor
  rw [mul_add,Matrix.trace_add,←mul_assoc,←mul_assoc,adjoint_single_oriented_triangle,adjoint_single_oriented_triangle]
  rw [Matrix.trace_mul_cycle B C A,Matrix.trace_mul_cycle C B A]
  ring

theorem mixed_gauge_gravity(A:M N):trace (insertion A)=0:=by
  simp [insertion,Matrix.trace_sub,lr_trace,Matrix.trace_one,Fintype.card_fin,mul_comm]
/-- Any of the four adjoint Weyl fermions, or any integer multiplicity, has
zero selected perturbative consistent gauge triangle and mixed-gravity trace. -/
theorem all_four_gauge_anomalies(A B C:M N):
    (∑i:Fin 4,consistentColor A B C)=0 ∧ (∑i:Fin 4,trace (insertion A))=0:=by
  simp [gauge_triangle_zero,mixed_gauge_gravity]
#print axioms adjoint_single_oriented_triangle
#print axioms gauge_triangle_zero
#print axioms all_four_gauge_anomalies
end AdS5CFT4.Gauge.Background
