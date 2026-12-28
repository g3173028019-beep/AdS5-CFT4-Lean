import AdS5CFT4.Moduli.SU2MonopolePhaseGauss
/-! Static-gauge representative of the normalized global phase
velocity: A_0=−χdot Φ/v, ∂_0 A_i=∂_0Φ=0 on the selected
monopole. Thus the actual reduced electric curvature jet
is E_i=(χdot/v)D_iΦ and D_0Φ=0. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Matrix Filter Set MeasureTheory
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
open scoped BigOperators Topology

def phaseElectric(v speed r:ℝ)(n:Vec):Fin 3→Vec:=
    fun i a=>speed/v*baseD v r n i a

def staticGaugeElectric(v speed r:ℝ)(n:Vec):Fin 3→Vec:=
    fun i a=> -covJet n (gaugeProfile (PSK v) r)
      (-speed/v*PSH v r) (-speed/v*radialA v r) r i a

theorem actual_electric_jet(v speed r:ℝ)(n:Vec):
    staticGaugeElectric v speed r n=phaseElectric v speed r n:=by
  funext i a
  unfold staticGaugeElectric phaseElectric baseD radialA
  rw [raw_covariant,raw_covariant]
  ring

theorem static_gauge_D0_scalar(v speed r:ℝ)(n:Vec)(a:Fin 3):
    cross (fun b=>(-speed/v)*PSH v r*n b) (fun b=>PSH v r*n b) a=0:=by
  fin_cases a <;> norm_num [cross] <;>ring

theorem phase_gauss {v r:ℝ}(rp:0<r)(speed:ℝ)(n:Vec)(nn:D3BornInfeld.sq n=1)(a:Fin 3):
    covDivergence n (gaugeProfile (PSK v) r)
      (speed/v*radialA v r) (speed/v*radialC v r)
      (speed/v*radialAp v r) (speed/v*radialCp v r) r a=0:=by
  rw [actual_reduced_div nn]
  unfold radialAp radialA radialC gaugeProfile
  field_simp [rp.ne'];ring

theorem actual_electric_frob {v r:ℝ}(rp:0<r)(speed:ℝ)(n:Vec)(nn:D3BornInfeld.sq n=1):
    frob (phaseElectric v speed r n)=(speed/v)^2*radialDensity v r:=by
  unfold phaseElectric
  rw [frob_scaled,baseD_tensor rp n nn,radial_frob nn]
  rfl

theorem unit_basis:D3BornInfeld.sq (basis 0)=1:=by
  norm_num [D3BornInfeld.sq,dot,basis,δ]

def kinetic(v g2 speed:ℝ):ℝ:=
    ∫r in Ioi (0:ℝ),(4*π/g2)*r^2*
      (∑i:Fin 3,(Matrix.trace (colour (phaseElectric v speed r (basis 0) i)*
        colour (phaseElectric v speed r (basis 0) i))).re)

def inertia(v g2:ℝ):ℝ:=4*π/(g2*v)

theorem actual_phase_inertia {v:ℝ}(vp:0<v)(g2 speed:ℝ):
    kinetic v g2 speed=inertia v g2*speed^2/2:=by
  unfold kinetic
  simp_rw [trace_frob]
  have H:(∫r in Ioi (0:ℝ),4*π/g2*r^2*(frob (phaseElectric v speed r (basis 0))/2))=
      ∫r in Ioi (0:ℝ),(4*π/g2*(speed/v)^2/2)*(r^2*radialDensity v r):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change 4*π/g2*r^2*(frob (phaseElectric v speed r (basis 0))/2)=_
    rw [actual_electric_frob hr speed _ unit_basis];ring
  rw [H,integral_const_mul,measured_total_radial_energy vp]
  unfold inertia
  by_cases h:g2=0
  · simp [h]
  field_simp [vp.ne',h] <;> ring

def phaseFlux(v g2 speed r:ℝ):ℝ:=
    D3BIon.measuredFlux r (projection (basis 0) (phaseElectric v speed r (basis 0)))/g2

theorem actual_phase_flux {v r:ℝ}(rp:0<r)(g2 speed:ℝ):
    phaseFlux v g2 speed r=inertia v g2*speed*(1-PSK v r^2):=by
  have h:phaseElectric v speed r (basis 0)=radialTensor (basis 0)
      (speed/v*((1-PSK v r^2)/r^2)) (speed/v*(PSH v r*PSK v r/r)):=by
    unfold phaseElectric
    rw [baseD_tensor rp (basis 0) unit_basis]
    funext i a
    unfold radialTensor;ring
  unfold phaseFlux
  rw [h,radial_projection_raw,unit_basis,D3BIon.measuredFlux_actual]
  unfold inertia
  by_cases h:g2=0
  · simp [h]
  by_cases h2:v=0
  · simp [h2]
  field_simp [rp.ne',h,h2];ring

theorem actual_phase_flux_infty {v:ℝ}(vp:0<v)(g2 speed:ℝ):
    Tendsto (phaseFlux v g2 speed) atTop (𝓝 (inertia v g2*speed)):=by
  have H:Tendsto (fun r=>inertia v g2*speed*(1-PSK v r^2)) atTop (𝓝 (inertia v g2*speed)):=by
    simpa using (((PSK_infty vp).pow 2).const_sub 1).const_mul (inertia v g2*speed)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (actual_phase_flux hr g2 speed).symm

#print axioms actual_electric_jet
#print axioms phase_gauss
#print axioms actual_phase_inertia
#print axioms actual_phase_flux_infty
end AdS5CFT4.Moduli.SU2Monopole.Phase
