import AdS5CFT4.Gauge.NonAbelianWilsonSO6
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual finite SO6 color pairing and the radial Gauss generator
with a scalar vector in the defining six-dimensional representation.
Use D=d−B, [X,Y]=XY−YX, δB=∂Λ+[Λ,B].
The standard canonical spatial-field symplectic pairing is the
physical input. The selected radial generator's actual surface term
is derived with the noncommuting color connection intact. Transverse
integrated divergence is omitted in this homogeneous subsector, not
claimed to vanish for unrestricted boundary-dependent fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Matrix Real Set MeasureTheory
open scoped Matrix.Norms.Operator Interval

def traceC:M→L[ℝ]ℝ:=(Matrix.traceLinearMap (Fin 6) ℝ ℝ).toContinuousLinearMap
def pair (P X:M):ℝ:= -Matrix.trace (P*X)/2
def bracket (P X:M):M:=P*X-X*P
def chargeMatrix (φ p:Vec6):M:=Matrix.vecMulVec p φ-Matrix.vecMulVec φ p
def generator (B P Λ dΛ:M)(φ p:Vec6):ℝ:=
  pair P (dΛ+bracket Λ B)+dotProduct p (Λ*ᵥφ)

theorem pair_symm (P X:M):pair P X=pair X P:=by rw [pair,pair,trace_mul_comm]
theorem pair_add (P X Y:M):pair P (X+Y)=pair P X+pair P Y:=by
  simp [pair,Matrix.mul_add,Matrix.trace_add]
  ring
theorem pair_sub_left (P X Y:M):pair (P-X) Y=pair P Y-pair X Y:=by
  simp [pair,Matrix.sub_mul,Matrix.trace_sub]
  ring
theorem pair_add_left (P X Y:M):pair (P+X) Y=pair P Y+pair X Y:=by
  simp [pair,Matrix.add_mul,Matrix.trace_add]
  ring
theorem pair_bracket (P Λ B:M):pair P (bracket Λ B)=pair (bracket B P) Λ:=by
  unfold pair bracket
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,←Matrix.mul_assoc P Λ B,
    Matrix.trace_mul_cycle P Λ B]
  rw [Matrix.mul_assoc P B Λ]

theorem charge_skew (φ p:Vec6):(chargeMatrix φ p)ᵀ= -chargeMatrix φ p:=by
  simp [chargeMatrix,Matrix.transpose_sub,Matrix.transpose_vecMulVec,neg_sub]

theorem true_matter_charge (φ p:Vec6)(Λ:M)(skew:Λᵀ= -Λ):
    pair (chargeMatrix φ p) Λ=dotProduct p (Λ*ᵥφ):=by
  unfold pair chargeMatrix
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_mul_comm (Matrix.vecMulVec p φ) Λ,
    Matrix.trace_mul_comm (Matrix.vecMulVec φ p) Λ,Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,Matrix.trace_vecMulVec]
  have H:=Matrix.dotProduct_transpose_mulVec Λ p φ
  rw [skew,Matrix.neg_mulVec,dotProduct_neg] at H
  rw [dotProduct_comm (Λ*ᵥp) φ,←H,dotProduct_comm (Λ*ᵥφ) p]
  ring

theorem pair_jet {P Λ:ℝ→M}{dP dΛ:M}{s:ℝ}
    (DP:HasDerivAt P dP s)(DL:HasDerivAt Λ dΛ s):
    HasDerivAt (fun t=>pair (P t) (Λ t)) (pair dP (Λ s)+pair (P s) dΛ) s:=by
  have D:=traceC.hasFDerivAt.comp_hasDerivAt s (DP.fun_mul DL)
  have D':HasDerivAt (fun t=>Matrix.trace (P t*Λ t))
      (Matrix.trace (dP*Λ s+P s*dΛ)) s:=D
  unfold pair
  apply (D'.neg.div_const 2).congr_deriv
  rw [Matrix.trace_add]
  ring

theorem true_generator_divergence {B P Λ:ℝ→M}{φ p:ℝ→Vec6}{dP dΛ:M}{s:ℝ}
    (DP:HasDerivAt P dP s)(DL:HasDerivAt Λ dΛ s)
    (skew:(Λ s)ᵀ= -Λ s)
    (Gauss:dP-bracket (B s) (P s)=chargeMatrix (φ s) (p s)):
    HasDerivAt (fun t=>pair (P t) (Λ t))
      (generator (B s) (P s) (Λ s) dΛ (φ s) (p s)) s:=by
  apply (pair_jet DP DL).congr_deriv
  unfold generator
  rw [pair_add,pair_bracket,←true_matter_charge _ _ _ skew,←Gauss,pair_sub_left]
  ring

theorem actual_radial_nonAbelian_boundary {B P Λ:ℝ→M}{φ p:ℝ→Vec6}{R:ℝ}
    (DP:∀s∈uIcc 0 R,DifferentiableAt ℝ P s)
    (DL:∀s∈uIcc 0 R,DifferentiableAt ℝ Λ s)
    (skew:∀s∈uIcc 0 R,(Λ s)ᵀ= -Λ s)
    (Gauss:∀s∈uIcc 0 R,deriv P s-bracket (B s) (P s)=chargeMatrix (φ s) (p s))
    (hI:IntervalIntegrable (fun s=>generator (B s) (P s) (Λ s) (deriv Λ s) (φ s) (p s)) MeasureTheory.volume 0 R):
    (∫s in (0:ℝ)..R,generator (B s) (P s) (Λ s) (deriv Λ s) (φ s) (p s))=
      pair (P R) (Λ R)-pair (P 0) (Λ 0):=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs=>true_generator_divergence ((DP s hs).hasDerivAt) ((DL s hs).hasDerivAt) (skew s hs) (Gauss s hs)) hI

#print axioms true_matter_charge
#print axioms true_generator_divergence
#print axioms actual_radial_nonAbelian_boundary
end AdS5CFT4.Gauge.NonAbelianWilson
