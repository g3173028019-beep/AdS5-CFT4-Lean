import AdS5CFT4.Gauge.RindlerBulkRoot
import AdS5CFT4.Protected.TenGreenRadialGeodesic
/-! Actual continuation of the independently proved canonically
normalized massless five-dimensional Euclidean Green coefficient,
not a guessed function of the boost invariant. Use k=0 of the
original H5 radial source/ODE module. The AdS radius factor L^{-3}
is restored; analytic continuation has no poles inside the strip. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set
open AdS5CFT4.Protected.TenGreen.Radial
def continuedGreen(L:ℝ)(Z:ℂ):ℂ:=
    smallRoot Z^4*(3-smallRoot Z^2)/(2*(Real.pi:ℂ)^2*(L:ℂ)^3*(1-smallRoot Z^2)^3)
def thermalGreen(L r R h:ℝ)(z:ℂ):ℂ:=continuedGreen L (bulkZ L r R h z)
theorem Euclidean_green_match {L χ:ℝ}(lp:0<L)(hp:0<χ):
    continuedGreen L (Real.cosh χ:ℂ)=((canonical 0 (radialRoot χ)/L^3:ℝ):ℂ):=by
  rw [continuedGreen,real_root hp,ordinary_radial_read]
  unfold radialRoot
  push_cast
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem bulk_green_holo {L r R h:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R)(H:1≤h):
    DifferentiableOn ℂ (thermalGreen L r R h) strip:=by
  intro z hz
  let Q:=fun w=>smallRoot (bulkZ L r R h w)
  have D:DifferentiableAt ℂ Q z:=root_holomorphic lp rp Rp H hz
  have E:=bulk_slit lp rp Rp H hz
  have W:1-Q z^2≠0:=small_root_den_ne (Complex.slitPlane_ne_zero E.1) (Complex.slitPlane_ne_zero E.2)
  have hL:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr lp.ne'
  have hpi:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have K:DifferentiableAt ℂ (fun w=>1-Q w^2) z:=(differentiableAt_const (1:ℂ)).sub (D.pow 2)
  have C':2*(Real.pi:ℂ)^2*(L:ℂ)^3*(1-Q z^2)^3≠0:=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hpi)) (pow_ne_zero _ hL)) (pow_ne_zero _ W)
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun w=>Q w^4*(3-Q w^2)/(2*(Real.pi:ℂ)^2*(L:ℂ)^3*(1-Q w^2)^3)) z
  exact ((D.pow 4).mul ((differentiableAt_const (3:ℂ)).sub (D.pow 2))).div
    ((K.pow 3).const_mul _) C'
theorem true_bulk_KMS_reflection (L r R h:ℝ)(z:ℂ):
    thermalGreen L r R h (-z-period)=thermalGreen L r R h z:=by
  unfold thermalGreen bulkZ
  rw [cosh_periodic,Complex.cosh_neg]
theorem thermalGreen_selected_KMS {L r R h:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R)(H:1≤h):
    DifferentiableOn ℂ (thermalGreen L r R h) strip ∧
    ∀z∈strip,-z-period∈strip ∧ thermalGreen L r R h (-z-period)=thermalGreen L r R h z:=
  ⟨bulk_green_holo lp rp Rp H,fun z hz=>⟨strip_reversal hz,true_bulk_KMS_reflection L r R h z⟩⟩
#print axioms Euclidean_green_match
#print axioms thermalGreen_selected_KMS
end AdS5CFT4.Gauge.Rindler
