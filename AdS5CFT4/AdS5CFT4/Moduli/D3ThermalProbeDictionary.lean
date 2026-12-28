import AdS5CFT4.Moduli.D3ThermalProbeFree
/-! Holographic thermal probe checks using the independent measured
flux, Newton reduction, cutoff stress and black temperature. The
classical probe cost is the leading planar rank derivative of the
thermal free energy, not an assertion of exact finite-N equality.
The large Coulomb mass tail has an independent physical normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter AdS5CFT4.Moduli
open scoped Topology

/-- Same D3 tension convention as Probe4; fixed flux sets the actual
overall single-probe coefficient. -/
theorem probe_tension_flux {gs α L r:ℝ}(hg:0<gs)(ha:0<α)(hr:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    2*π^2*Probe4.tension3 gs α*L^4=N:=by
  have h:=(quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  unfold Probe4.tension3
  rw [h]
  field_simp [hg.ne',ha.ne',pi_ne_zero];ring

theorem normalized_probe_cost {gs α L H r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(hp:0<H)(hr:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    cost (Probe4.tension3 gs α) L H=π^2*(N:ℝ)*(Black.hawkingT L H)^4/4:=by
  have h:=probe_tension_flux hg ha hr N flux
  unfold cost Black.hawkingT
  field_simp [lp.ne',pi_ne_zero]
  linear_combination 2*h

def thermalFreeDensity(L H G:ℝ):ℝ:=Black.energy L H G-Black.hawkingT L H*Black.horizonEntropy L H G
theorem free_from_stress_and_area {L H G:ℝ}(lp:0<L)(hp:0<H):
    thermalFreeDensity L H G= -Black.pressure L H G:=by
  unfold thermalFreeDensity
  linarith only [(Black.equilibrium_identities (G:=G) lp hp).2]

theorem normalized_thermal_free {gs α L G10 G5 H r:ℝ}
    (hg:0<gs)(ha:0<α)(lp:0<L)(g10p:0<G10)(g5p:0<G5)(hp:0<H)(hr:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    thermalFreeDensity L H G5= -(π^2/8)*(N:ℝ)^2*(Black.hawkingT L H)^4:=by
  rw [free_from_stress_and_area lp hp]
  have h:=D3_five_newton_factor hg ha lp g10p g5p hr N flux iib red
  unfold Black.pressure Black.hawkingT
  field_simp [lp.ne',g5p.ne',pi_ne_zero] at h ⊢
  linear_combination -2*h

def planarFree(N T:ℝ):ℝ:= -(π^2/8)*N^2*T^4
theorem planar_rank_derivative(N T:ℝ):
    HasDerivAt (fun n=>planarFree n T) (-(π^2/4)*N*T^4) N:=by
  unfold planarFree
  apply (((hasDerivAt_pow 2 N).const_mul (-(π^2/8))).mul_const (T^4)).congr_deriv
  ring
theorem rank_removal_check {gs α L H r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(hp:0<H)(hr:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    -deriv (fun n=>planarFree n (Black.hawkingT L H)) N=
      cost (Probe4.tension3 gs α) L H∧
    planarFree ((N:ℝ)-1) (Black.hawkingT L H)-planarFree N (Black.hawkingT L H)=
      cost (Probe4.tension3 gs α) L H-π^2*(Black.hawkingT L H)^4/8:=by
  rw [(planar_rank_derivative (N:ℝ) (Black.hawkingT L H)).deriv,
    normalized_probe_cost hg ha lp hp hr N flux]
  unfold planarFree
  constructor<;>ring

def lambda(gs:ℝ)(N:ℕ):ℝ:=4*π*gs*N
theorem UV_mass_tail {gs α L H r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(hp:0<H)(hr:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    Tendsto (fun m=>m^4*renFree (Probe4.tension3 gs α) L H (2*π*α*m)) atTop
      (𝓝 (-π^2*(N:ℝ)*(lambda gs N)^2*(Black.hawkingT L H)^8/256)):=by
  have tp:0<2*π*α:=by positivity
  have h:=probe_tension_flux hg ha hr N flux
  have hL:= (quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  have rel:L^4=lambda gs N*α^2:=by unfold lambda;linear_combination hL
  have q: Tendsto (fun m:ℝ=>2*π*α*m) atTop atTop:=tendsto_id.const_mul_atTop tp
  have w:=(actual_UV_tail lp hp (Probe4.tension3 gs α)).comp q
  have w':Tendsto (fun m:ℝ=>(2*π*α*m)^4*renFree (Probe4.tension3 gs α) L H (2*π*α*m))
      atTop (𝓝 (-Probe4.tension3 gs α*H^8/(8*L^4))):=w
  have j:=w'.div_const ((2*π*α)^4)
  have c:(-Probe4.tension3 gs α*H^8/(8*L^4))/((2*π*α)^4)=
      -π^2*(N:ℝ)*(lambda gs N)^2*(Black.hawkingT L H)^8/256:=by
    unfold Black.hawkingT
    have r2:L^8=(lambda gs N)^2*α^4:=by rw [show L^8=(L^4)^2 by ring,rel];ring
    have tn:Probe4.tension3 gs α=(N:ℝ)/(2*π^2*L^4):=by
      apply (eq_div_iff (by positivity)).mpr
      linear_combination h
    have l2:(lambda gs N)^2=L^8/α^4:=by
      apply (eq_div_iff (pow_ne_zero _ ha.ne')).mpr
      exact r2.symm
    rw [tn,l2]
    field_simp [lp.ne',ha.ne',pi_ne_zero];ring
  rw [c] at j
  apply j.congr
  intro m
  field_simp [tp.ne']

#print axioms normalized_probe_cost
#print axioms normalized_thermal_free
#print axioms rank_removal_check
#print axioms UV_mass_tail
end AdS5CFT4.Moduli.ThermalProbe
