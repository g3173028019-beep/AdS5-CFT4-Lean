import AdS5CFT4.Localization.NearBPSCuspResponse
import AdS5CFT4.Localization.PlanarDefect
/-! In the already measured planar circle response, take strong coupling
at fixed finite cusp angle. The leading classical coefficient and
subleading constant follow from the actual previous edge derivative,
not differentiation of a formal strong expansion.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.NearBPSCusp
def planarH(lam φ:ℝ):ℝ:=
  2*φ/factor φ*circleResponse (fun l↦besselRatio (l/4)) (effective lam φ)
theorem planar_strong{φ:ℝ}(P:|φ|<π):
    Tendsto (fun lam:ℝ↦planarH lam φ-φ*sqrt lam/(2*π^2*sqrt (factor φ)))
      atTop (𝓝 (-3*φ/(4*π^2*factor φ))):=by
  have F:=factor_pos P
  have T:=(planar_response_strong.comp (tendsto_id.atTop_mul_const F)).const_mul (2*φ/factor φ)
  rw [show (2*φ/factor φ)*(-3/(8*π^2))= -3*φ/(4*π^2*factor φ) by ring] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam L
  change (2*φ/factor φ)*(circleResponse (fun l↦besselRatio (l/4)) (lam*factor φ)-sqrt (lam*factor φ)/(4*π^2))=
    planarH lam φ-φ*sqrt lam/(2*π^2*sqrt (factor φ))
  unfold planarH effective
  rw [Real.sqrt_mul L.le]
  field_simp [F.ne',pi_ne_zero,show sqrt (factor φ)≠0 by positivity]
  rw [← Real.sq_sqrt F.le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg (factor φ))]
  ring
#print axioms planar_strong
end AdS5CFT4.Localization.NearBPSCusp
