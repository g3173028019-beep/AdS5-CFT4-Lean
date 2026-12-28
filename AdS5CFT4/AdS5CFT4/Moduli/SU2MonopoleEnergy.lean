import AdS5CFT4.Moduli.SU2MonopoleReducedEnergy
import AdS5CFT4.Moduli.SU2MonopolePhysical
/-! Full matrix/cartesian density reduction candidate, dependent on
the two pending composed field derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Matrix Filter Set MeasureTheory
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot)
open scoped Topology BigOperators
def physicalDensity(g2:ℝ)(K H:ℝ→ℝ)(x:Vec):ℝ:=
  ((∑i:Fin 3,(Matrix.trace (colour (actualB K x i)*colour (actualB K x i))).re)+
   (∑i:Fin 3,(Matrix.trace (colour (actualD K H x i)*colour (actualD K H x i))).re))/g2
theorem actual_PS_density {v:ℝ}(vp:0<v){x:Vec}(xp:x≠0)(g2:ℝ):
    physicalDensity g2 (PSK v) (PSH v) x=radialDensity v (radius x)/g2:=by
  have d:=PSH_jet vp (radius_pos xp)
  have eq:actualD (PSK v) (PSH v) x=radialTensor (normal x)
      ((1-PSK v (radius x)^2)/radius x^2) (PSH v (radius x)*PSK v (radius x)/radius x):=by
    funext i a;exact covariant_actual xp d i a
  have B:=actual_PS_bogomolny vp xp
  unfold physicalDensity
  rw [trace_frob,trace_frob,B]
  have n:frob (fun i a=> -actualD (PSK v) (PSH v) x i a)=frob (actualD (PSK v) (PSH v) x):=by
    unfold frob;simp only [neg_sq]
  rw [n,eq,radial_frob (normalized xp)]
  unfold radialDensity;ring

theorem actual_spherical_energy {v r:ℝ}(vp:0<v)(rp:0<r)(g2:ℝ):
    (∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,
      (sphericalTangent r θ φ).det*physicalDensity g2 (PSK v) (PSH v) (sphericalPoint r θ φ))=
      4*π*r^2*radialDensity v r/g2:=by
  have h(θ φ:ℝ):physicalDensity g2 (PSK v) (PSH v) (sphericalPoint r θ φ)=radialDensity v r/g2:=by
    rw [actual_PS_density vp (spherical_nonzero rp θ φ),spherical_radius rp.le]
  simp_rw [spherical_jacobian,h]
  change AdS5CFT4.Moduli.D3BIon.measuredFlux r (radialDensity v r/g2)=_
  rw [AdS5CFT4.Moduli.D3BIon.measuredFlux_actual]
  ring
#print axioms actual_PS_density
#print axioms actual_spherical_energy
end AdS5CFT4.Moduli.SU2Monopole
