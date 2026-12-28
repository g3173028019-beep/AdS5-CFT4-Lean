import AdS5CFT4.Moduli.SU2MonopoleEnergy
import AdS5CFT4.Moduli.SU2MonopoleReducedFlux
/-! Full Cartesian magnetic flux bridge, pending the composed
Cartesian derivative receipt. The reduced radial counterpart is
treated separately. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Matrix Filter Set
open AdS5CFT4.Moduli.D3BornInfeld (Vec)
open scoped Topology BigOperators
theorem actual_magnetic_projection {v:ℝ}(vp:0<v){x:Vec}(xp:x≠0):
    projection (normal x) (actualB (PSK v) x)= -(1-PSK v (radius x)^2)/(radius x)^2:=by
  have d:=PSK_jet vp (radius_pos xp)
  have e:actualB (PSK v) x=radialTensor (normal x) (-(1-PSK v (radius x)^2)/(radius x)^2)
      ((-PSK v (radius x)*PSH v (radius x))/radius x):=by
    funext i a;exact magnetic_actual xp d i a
  rw [e,radial_projection_raw,normalized xp];ring

def measuredMonopoleFlux(v r:ℝ):ℝ:=∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,
    r^2*sin θ*projection (normal (sphericalPoint r θ φ)) (actualB (PSK v) (sphericalPoint r θ φ))
theorem actual_flux {v r:ℝ}(vp:0<v)(rp:0<r):
    measuredMonopoleFlux v r= -4*π*(1-PSK v r^2):=by
  have h(θ φ:ℝ):projection (normal (sphericalPoint r θ φ)) (actualB (PSK v) (sphericalPoint r θ φ))=
      -(1-PSK v r^2)/r^2:=by
    rw [actual_magnetic_projection vp (spherical_nonzero rp θ φ),spherical_radius rp.le]
  unfold measuredMonopoleFlux
  simp_rw [h]
  change AdS5CFT4.Moduli.D3BIon.measuredFlux r (-(1-PSK v r^2)/r^2)=_
  rw [AdS5CFT4.Moduli.D3BIon.measuredFlux_actual]
  field_simp [rp.ne'];ring
theorem magnetic_flux_infty {v:ℝ}(vp:0<v):
    Tendsto (measuredMonopoleFlux v) atTop (𝓝 (-4*π)):=by
  have h:=(((PSK_infty vp).pow 2).const_sub 1).const_mul (-4*π)
  apply (show Tendsto (fun r=> -4*π*(1-PSK v r^2)) atTop (𝓝 (-4*π)) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (actual_flux vp hr).symm
theorem magnetic_flux_core {v:ℝ}(vp:0<v):
    Tendsto (measuredMonopoleFlux v) (𝓝[>]0) (𝓝 0):=by
  have h:=(((PSK_zero vp).pow 2).const_sub 1).const_mul (-4*π)
  apply (show Tendsto (fun r=> -4*π*(1-PSK v r^2)) (𝓝[>]0) (𝓝 0) by simpa using h).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (actual_flux vp hr).symm
#print axioms magnetic_flux_infty
#print axioms magnetic_flux_core
end AdS5CFT4.Moduli.SU2Monopole
