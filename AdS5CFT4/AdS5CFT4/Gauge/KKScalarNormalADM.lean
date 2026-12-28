import AdS5CFT4.Gauge.KKScalarNormalMetric
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual spacelike-normal extrinsic curvature of the true
block metric, and its ADM scalar combination. Standard
Gauss-Codazzi supplies the first-derivative Einstein metric
representative Tr(K)^2−Tr(K²) modulo the normal total divergence
when the slice intrinsic curvature is held fixed. We derive
the measured K via original Christoffel components; no RR
five-form action is included in this metric-only step. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators Matrix
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def normalRaisedK(a ad:ℝ)(H Hd:SMat κ):SMat κ:=H⁻¹*normalExtrinsic a ad H Hd
def normalADM(a ad:ℝ)(H Hd:SMat κ):ℝ:=
    (normalRaisedK a ad H Hd).trace^2-
    (normalRaisedK a ad H Hd*normalRaisedK a ad H Hd).trace

theorem actual_normal_extrinsic_matrix {a:ℝ}(ha:0<a)(ad:ℝ)(H Hd:SMat κ)(hH:H.det≠0)(hd:Hdᵀ=Hd):
    normalExtrinsic a ad H Hd=(1/(2*sqrt a))•Hd:=by
  ext i j
  rw [actual_normal_extrinsic ha ad H Hd hH hd i j]
  simp [Matrix.smul_apply,smul_eq_mul]
  ring

theorem actual_normal_raisedK {a:ℝ}(ha:0<a)(ad:ℝ)(H Hd:SMat κ)(hH:H.det≠0)(hd:Hdᵀ=Hd):
    normalRaisedK a ad H Hd=(1/(2*sqrt a))•(H⁻¹*Hd):=by
  unfold normalRaisedK
  rw [actual_normal_extrinsic_matrix ha ad H Hd hH hd,Matrix.mul_smul]

theorem actual_normal_ADM {a:ℝ}(ha:0<a)(ad:ℝ)(H Hd:SMat κ)(hH:H.det≠0)(hd:Hdᵀ=Hd):
    normalADM a ad H Hd=(((H⁻¹*Hd).trace)^2-((H⁻¹*Hd)*(H⁻¹*Hd)).trace)/(4*a):=by
  unfold normalADM
  rw [actual_normal_raisedK ha ad H Hd hH hd,Matrix.trace_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Matrix.trace_smul]
  simp only [smul_eq_mul]
  have E:(2*sqrt a)^2=4*a:=by rw [mul_pow,sq_sqrt ha.le];ring
  rw [mul_pow,div_pow,one_pow,E]
  rw [show (1/(2*sqrt a))*(1/(2*sqrt a))=1/(4*a) by
    rw [div_mul_div_comm,one_mul,←pow_two,E]]
  ring
#print axioms actual_normal_raisedK
#print axioms actual_normal_ADM
end AdS5CFT4.Gauge.KKNonAbelian
