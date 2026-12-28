import AdS5CFT4.Gauge.SO6MatrixAction
import AdS5CFT4.Gauge.IIBKKTensorRR
/-! Reuse the independently checked dimension-independent actual
Jacobi derivative of a finite-matrix determinant for the scalar
unimodular tangent; no old IIB dynamics is imported physically. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
theorem true_determinant_tangent {T:Mat}(ht:T.det=1)(H:Mat):
    HasDerivAt (fun t:ℝ=>(T+t•H).det) 0 0 ↔(T⁻¹*H).trace=0:=by
  have D:=AdS5CFT4.Gauge.IIBLinear.GL.determinant_general_jet T H (by rw [ht];norm_num)
  rw [ht,one_mul] at D
  exact ⟨fun h=>D.unique h,fun h=>D.congr_deriv h⟩
#print axioms true_determinant_tangent
end AdS5CFT4.Gauge.SO6
