import AdS5CFT4.SUSY.SupercurrentConservationDirac
/-! Actual coordinate derivative product rule for each matrix
bilinear in the classical canonical supercurrent; the internal
six reduced directions have zero ordinary derivative and their
adjoint commutator trace cancels. The exterior coefficient
derivative is an explicit additive Leibniz map, and the even
connection here has ordinary complex scalar entries; arbitrary
nilpotent even connection requires its corresponding trace-cycle
input and is not constructed in this leaf. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

theorem actual_trace_coordinate_derivative(δ:Grass ℂ V→+Grass ℂ V)
 (prod:∀x y,δ (x*y)=δ x*y+x*δ y)(F P:Mat N V):
 δ (Matrix.trace (F*P))=
 Matrix.trace ((F.map δ)*P+F*(P.map δ)):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.add_apply,Matrix.map_apply,map_sum,
    prod,Finset.sum_add_distrib]
def evenAdjoint(B:EvenColor N ℂ)(F:Mat N V):Mat N V:=evenEmbed B*F-F*evenEmbed B
theorem actual_covariant_trace_cancel(B:EvenColor N ℂ)(F P:Mat N V):
 Matrix.trace (evenAdjoint B F*P+F*evenAdjoint B P)=0:=by
 unfold evenAdjoint
 simp only [sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,mul_assoc]
 rw [even_trace_cycle]
 simp only [mul_assoc]
 abel
theorem actual_covariant_trace_product(δ:Grass ℂ V→+Grass ℂ V)
 (prod:∀x y,δ (x*y)=δ x*y+x*δ y)
 (B:EvenColor N ℂ)(F P:Mat N V):
 δ (Matrix.trace (F*P))=
 Matrix.trace (((F.map δ)+evenAdjoint B F)*P+F*((P.map δ)+evenAdjoint B P)):=by
 rw [actual_trace_coordinate_derivative δ prod]
 simp only [add_mul,mul_add,Matrix.trace_add]
 have Z:=actual_covariant_trace_cancel B F P
 rw [Matrix.trace_add] at Z
 calc
  _=Matrix.trace (F.map δ*P)+Matrix.trace (F*P.map δ)+
     (Matrix.trace (evenAdjoint B F*P)+Matrix.trace (F*evenAdjoint B P)):=by rw [Z,add_zero]
  _=_:=by abel
#print axioms actual_trace_coordinate_derivative
#print axioms actual_covariant_trace_cancel
#print axioms actual_covariant_trace_product
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
