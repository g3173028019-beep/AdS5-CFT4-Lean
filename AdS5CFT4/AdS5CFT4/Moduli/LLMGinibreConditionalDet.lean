import AdS5CFT4.Moduli.LLMGinibreQRBlock
/-! Fubini at a fixed first row + unitary change only in the remaining
independent rows + exact gamma radial moment. Recursive determinant
moments are computed from the original matrix law, including K>N and
N=0; no eigenvalue Jacobian, matrix integral evaluation or QR random
factor independence is imported. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open Matrix MeasureTheory Set
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped BigOperators ENNReal Topology

def dweight(n k:ℕ)(A:Rows n n):ℝ≥0∞:=ENNReal.ofReal (‖(Matrix.of A).det‖^(2*k))
def dint(n k:ℕ):ℝ≥0∞:=∫⁻A:Rows n n,dweight n k A ∂rows n n
theorem dweight_meas(n k:ℕ):Measurable (dweight n k):=by
  unfold dweight;simp only [Matrix.det_apply',Matrix.of_apply];fun_prop

theorem conditional_det(n k:ℕ)(x:Fin (n+1)→ℂ):
    (∫⁻Y:Rows n (n+1), dweight (n+1) k (Fin.cons x Y) ∂rows n (n+1))=
    ENNReal.ofReal (‖pack _ x‖^(2*k))*dint n k:=by
  obtain ⟨u,ux⟩:=orthogonal_axis x
  let res:=fun Y:Rows n (n+1)↦minorTail (rotateRows u Y)
  have law:MeasurePreserving res (rows n (n+1)) (rows n n):=(minor_law n).comp (rows_rotate_law u)
  have factor(Y:Rows n (n+1)):dweight (n+1) k (Fin.cons x Y)=ENNReal.ofReal (‖pack _ x‖^(2*k))*dweight n k (res Y):=by
    have m:=rotate_det_norm u (appendRow x Y)
    rw [rotate_append,ux,append_axis,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at m
    unfold dweight;change ENNReal.ofReal (‖(appendRow x Y).det‖^(2*k))=_
    rw [←m,mul_pow,ENNReal.ofReal_mul (by positivity)]
  simp_rw [factor];rw [lintegral_const_mul (f:=fun Y↦dweight n k (res Y)) _ ((dweight_meas n k).comp law.measurable),law.lintegral_comp (dweight_meas n k)]

  rfl
#print axioms conditional_det
end AdS5CFT4.Moduli.LLM.Ginibre
