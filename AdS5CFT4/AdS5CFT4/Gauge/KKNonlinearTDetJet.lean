import AdS5CFT4.Gauge.IIBKKTensorRR
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Generic real first determinant jet along the actual matrix
T+tH, and its inverse-square-root normalization response.
This is Jacobi's formula via the true determinant polynomial,
with a nonsingular factor, not a formal postulated variation. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators Polynomial
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev JMat(ι:Type*):=Matrix ι ι ℝ

theorem actual_jacobi_matrix_jet(G H:JMat ι)(hG:G.det≠0):
    HasDerivAt (fun t:ℝ=>(G+t•H).det) (G.det*(G⁻¹*H).trace) 0:=
  AdS5CFT4.Gauge.IIBLinear.GL.determinant_general_jet G H hG

theorem actual_inverse_sqrt_det_jet(G H:JMat ι)(hG:0<G.det):
    HasDerivAt (fun t:ℝ=>π^3/sqrt (G+t•H).det)
      (-π^3*(G⁻¹*H).trace/(2*sqrt G.det)) 0:=by
  have D:HasDerivAt (fun t:ℝ=>sqrt (G+t•H).det)
      (G.det*(G⁻¹*H).trace/(2*sqrt G.det)) 0:=by
    simpa using (actual_jacobi_matrix_jet G H hG.ne').sqrt (by simpa using hG.ne')
  have Q:HasDerivAt (fun t:ℝ=>π^3/sqrt (G+t•H).det)
      ((0*sqrt (G+(0:ℝ)•H).det-π^3*(G.det*(G⁻¹*H).trace/(2*sqrt G.det)))/
        (sqrt (G+(0:ℝ)•H).det)^2) 0:=
    (hasDerivAt_const (0:ℝ) (π^3)).div D (by simp [sqrt_ne_zero'.mpr hG])
  apply Q.congr_deriv
  simp only [zero_smul,add_zero,zero_mul,zero_sub,sq_sqrt hG.le]
  field_simp [sqrt_ne_zero'.mpr hG,hG.ne']
  <;>ring
#print axioms actual_jacobi_matrix_jet
#print axioms actual_inverse_sqrt_det_jet
end AdS5CFT4.Gauge.KKNonAbelian
