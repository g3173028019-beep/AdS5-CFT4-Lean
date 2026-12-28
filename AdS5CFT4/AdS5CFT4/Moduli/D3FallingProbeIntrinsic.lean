import AdS5CFT4.Moduli.D3FallingProbeLocalCurvature
import AdS5CFT4.Moduli.D3FallingProbeEndpoint

/-! Intrinsic geometry of the actual induced flat spatial metric:
the scale-factor equation follows from the measured DBI energy,
not four-dimensional Einstein matter. Curvature diverges in the
finite proper-time endpoint even though the selected ambient throat
is the regular constant-curvature AdS5×S5 geometry. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Matrix Real Filter Set
open scoped Topology BigOperators
open AdS5CFT4.Gauge.FLRW

def scalePrime(L E τ:ℝ):ℝ:=radialPrime L E τ/L
def scaleSecond(L E τ:ℝ):ℝ:=radialSecond L E τ/L

theorem scale_jet {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    HasDerivAt (scale L E) (scalePrime L E τ) τ:=
    (physical_radial_jet lp ep tp).div_const L

theorem scale_slope_jet {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    HasDerivAt (scalePrime L E) (scaleSecond L E τ) τ:=
    (radial_second_jet lp ep tp).div_const L

theorem intrinsic_scale_pos {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    0<scale L E τ:=div_pos (radius_pos lp ep tp) lp

theorem actual_embedded_FRW {L E:ℝ}(lp:0<L)(ep:0<E)(n:FiveSphere)(x:X4)(xp:0<x 0):
    actualInduced L E (x 0) n=frwMetric (scale L E) x:=by
  rw [actual_induced_FRW lp ep xp]
  rfl

theorem true_radial_hubble {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    (radialPrime L E τ/radius L E τ)^2=
      2*E*L^2/(radius L E τ)^4+E^2*L^6/(radius L E τ)^8:=by
  rw [div_pow,physical_radial_speed_sq lp ep tp]
  unfold h
  field_simp [(radius_pos lp ep tp).ne'] <;>ring

theorem actual_Friedmann_read {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    (deriv (scale L E) τ/scale L E τ)^2=
      2*E/(L^2*(scale L E τ)^4)+E^2/(L^2*(scale L E τ)^8):=by
  rw [(scale_jet lp ep tp).deriv]
  unfold scalePrime scale
  rw [show radialPrime L E τ/L/(radius L E τ/L)=radialPrime L E τ/radius L E τ by
    field_simp [lp.ne',(radius_pos lp ep tp).ne'] ]
  rw [true_radial_hubble lp ep tp]
  field_simp [lp.ne',(radius_pos lp ep tp).ne'] <;>ring

theorem radial_acceleration_read {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    radialSecond L E τ/radius L E τ=4*E*L^2/(radius L E τ)^4-
       3*(radialPrime L E τ/radius L E τ)^2:=by
  unfold radialSecond radialPrime
  field_simp [(radius_pos lp ep tp).ne'] <;>ring

theorem actual_intrinsic_curvature {L E:ℝ}(lp:0<L)(ep:0<E)(x:X4)(xp:0<x 0):
    inducedScalar (scale L E) x= -12*E^2/(L^2*(scale L E (x 0))^8):=by
  rw [actual_local_scalar (fun t ht=>(intrinsic_scale_pos lp ep ht).ne')
    (fun t ht=>scale_jet lp ep ht) xp (scale_slope_jet lp ep xp)]
  unfold scaleSecond scalePrime scale
  have P:=radius_pos lp ep xp
  rw [show radialSecond L E (x 0)/L/(radius L E (x 0)/L)=
    radialSecond L E (x 0)/radius L E (x 0) by field_simp [lp.ne',P.ne'],
    show radialPrime L E (x 0)/L/(radius L E (x 0)/L)=
    radialPrime L E (x 0)/radius L E (x 0) by field_simp [lp.ne',P.ne']]
  rw [radial_acceleration_read lp ep xp,true_radial_hubble lp ep xp]
  field_simp [lp.ne',P.ne']
  ring

theorem actual_curvature_singularity {L E:ℝ}(lp:0<L)(ep:0<E):
    Tendsto (fun τ:ℝ=>inducedScalar (scale L E) (fun _=>τ)) (𝓝[>]0) atBot:=by
  have R:=(tendsto_inv_nhdsGT_zero.comp (actual_radius_tip lp ep))
  have P:0<L^6*E^2*12:=by positivity
  have T: Tendsto (fun τ:ℝ=>-12*E^2*L^6*(radius L E τ)⁻¹^8) (𝓝[>]0) atBot:=
    ((tendsto_pow_atTop (by norm_num:8≠(0:ℕ))).comp R).const_mul_atTop_of_neg (show -12*E^2*L^6<0 by linarith only [P])
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with τ ht
  have tp:0<τ:=ht
  rw [actual_intrinsic_curvature lp ep (fun _=>τ) tp]
  unfold scale
  field_simp [lp.ne',(radius_pos lp ep tp).ne'] <;>ring

#print axioms actual_Friedmann_read
#print axioms actual_intrinsic_curvature
#print axioms actual_curvature_singularity
end AdS5CFT4.Moduli.FallingProbe
