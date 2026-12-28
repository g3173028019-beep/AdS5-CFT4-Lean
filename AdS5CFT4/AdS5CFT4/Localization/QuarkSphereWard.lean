import AdS5CFT4.Localization.PlanarDefect
/-! # Exact localized 4d heavy-quark spherical entropy
For the normalized trace, S_W=log W−(4/3)λ∂λ log W; an unnormalized
fundamental trace adds log N. The entanglement/stress and stress/scalar
supersymmetric Ward identities are physical inputs (1312.5682 §4).
All coefficients below are derived from the measured gauge Wilson circle. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.QuarkSphereWard
def S (W : ℝ→ℝ) (l : ℝ) := log (W l)-(4/3)*l*deriv (fun t ↦log (W t)) l
theorem response (W : ℝ→ℝ) (l : ℝ) : S W l=log (W l) -(8*π^2/3)*circleResponse W l := by
  unfold S circleResponse;field_simp [pi_ne_zero] <;> ring
theorem finite {N : ℕ} (n0 : 0<N) {l : ℝ} (hl : 0<l) :
    S (circleU N) l=log (sourceLoop N (l/(4*N)))-l/(3*N)*
      (1/2+assocSlope N (l/(4*N))/associatedAtNeg N (l/(4*N))) := by
  rw [response,responseU_exact n0 hl,circleU_eq l hl.le]
  have n : (N:ℝ)≠0 := by exact_mod_cast n0.ne'
  field_simp [pi_ne_zero,n] <;>ring
theorem center {N : ℕ} (n0 : 0<N) {l : ℝ} (hl : 0<l) :
    S (circleSU N) l=S (circleU N) l+l/(24*N^2) := by
  have n : (0:ℝ)<N := by exact_mod_cast n0
  have p:=sourceLoop_positive n0 (z:=l/(4*N)) (by positivity)
  rw [response,response,responseSU_subtract n0 hl,circleSU_eq n0 l hl.le,circleU_eq l hl.le,
    Real.log_mul (exp_ne_zero _) p.ne',log_exp]
  field_simp [pi_ne_zero,n.ne'];ring
/-- No differentiation of a big-O statement: the measured edge separately
controls the Wilson mass and its first tilted moment. -/
theorem strong :
    Tendsto (fun l : ℝ ↦ S (fun t ↦ besselRatio (t/4)) l - √l/3 + (3/4)*log l)
      atTop (𝓝 (1+log (√(2/π)))) := by
  have h0 : 0<√(2/π) := by positivity
  have M:=planar_strong_coupling.log h0.ne'
  have D:=M.sub (planar_response_strong.const_mul (8*π^2/3))
  rw [show log (√(2/π))-(8*π^2/3)*(-3/(8*π^2))=1+log (√(2/π)) by field_simp [pi_ne_zero];ring] at D
  apply D.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  have p : 0<besselRatio (l/4) := by
    have P:=planarL_pos (√l)
    rw [planarL,semicircle_laplace,div_pow,sq_sqrt hl.le] at P;norm_num at P;exact P
  change log (l^(3/4:ℝ)*exp (-√l)*besselRatio (l/4))-(8*π^2/3)*(circleResponse (fun t ↦ besselRatio (t/4)) l-√l/(4*π^2))=_
  rw [response,Real.log_mul (by positivity) p.ne',Real.log_mul (by positivity) (exp_ne_zero _),
    Real.log_rpow hl,Real.log_exp]
  field_simp [pi_ne_zero];ring
#print axioms finite
#print axioms center
#print axioms strong
end AdS5CFT4.Localization.QuarkSphereWard



