import AdS5CFT4.Gauge.SphereTensorPhysicalProfile
/-! Actual boundary readout of the regular high-temperature static
global tensor. The normalized horizon value is strictly reduced;
the ODE and both source endpoints are genuine field functions. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open AdS5CFT4.Moduli.Global Real Filter Set
open scoped Topology
def physicalResponse(L H:ℝ)(ha:2<H^2/L^2)(r:ℝ):ℝ:=
  radialProfile L H ha r/sol (H^2/L^2) ha oneX
theorem radial_second {L H r:ℝ}(hp:0<H)(hr:H<r)(ha:2<H^2/L^2):
    DifferentiableAt ℝ (deriv (radialProfile L H ha)) r:=by
  obtain ⟨A,B⟩:=radialX_inside hp hr
  have J:DifferentiableAt ℝ (fun r=>deriv (profile (H^2/L^2) ha) (radialX H r)) r:=
    (compact_second ha A B).comp r (radialX_jet (hp.trans hr)).differentiableAt
  have K:DifferentiableAt ℝ (radialXD H) r:=by
    unfold radialXD
    have D:DifferentiableAt ℝ (fun r:ℝ=>r^3) r:=by fun_prop
    have C:DifferentiableAt ℝ (fun _:ℝ=>2*H^2) r:=differentiableAt_const _
    exact C.div D (pow_ne_zero _ (hp.trans hr).ne')
  have E:deriv (radialProfile L H ha)=ᶠ[𝓝 r](fun t=>deriv (profile (H^2/L^2) ha) (radialX H t)*radialXD H t):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (radial_profile_jet ha (hp.trans ht)).deriv
  exact (J.mul K).congr_of_eventuallyEq E
theorem true_original_static {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(ha:2<H^2/L^2):
    ∀i j,residual L (mass L H) r
      (pack (radialProfile L H ha r) (deriv (radialProfile L H ha) r) (deriv (deriv (radialProfile L H ha)) r)) i j=0:=
  (static_original_flux (hp.trans hr) (radialProfile L H ha) (radial_second hp hr ha)).2
    (original_static_ode hl hp hr ha).deriv
theorem radialX_UV(H:ℝ):Tendsto (radialX H) atTop (𝓝 1):=by
  have I:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  change Tendsto (fun r:ℝ=>1-H^2/r^2) atTop (𝓝 1)
  simpa [div_eq_mul_inv,inv_pow] using ((I.pow 2).const_mul (H^2)).const_sub 1
theorem profile_UV {a:ℝ}(ha:2<a):
    profile a ha 1=sol a ha oneX:=profile_agrees ha oneX
theorem response_UV {L H:ℝ}(ha:2<H^2/L^2):
    Tendsto (physicalResponse L H ha) atTop (𝓝 1):=by
  have P:Tendsto (radialProfile L H ha) atTop (𝓝 (sol (H^2/L^2) ha oneX)):=by
    have C:=((primitive_cont (show 0<H^2/L^2 by linarith) (sol (H^2/L^2) ha)).continuousAt (x:=1)).tendsto
    have T:=C.comp (radialX_UV H)
    change Tendsto (radialProfile L H ha) atTop (𝓝 (profile (H^2/L^2) ha 1)) at T
    rwa [profile_UV ha] at T
  have D:sol (H^2/L^2) ha oneX≠0:=by have P:=sol_positive ha oneX;linarith
  change Tendsto (fun r=>radialProfile L H ha r/sol (H^2/L^2) ha oneX) atTop (𝓝 1)
  simpa [D] using P.div_const (sol (H^2/L^2) ha oneX)
theorem response_horizon {L H:ℝ}(hp:0<H)(ha:2<H^2/L^2):
    physicalResponse L H ha H=normalized (H^2/L^2) ha zeroX:=by
  have X:radialX H H=0:=by unfold radialX;rw [div_self (pow_ne_zero _ hp.ne')];ring
  unfold physicalResponse radialProfile normalized
  rw [X,show profile (H^2/L^2) ha 0=sol (H^2/L^2) ha zeroX from profile_agrees ha zeroX]
theorem actual_horizon_bound {L H:ℝ}(hp:0<H)(ha:2<H^2/L^2):
    0<physicalResponse L H ha H ∧ physicalResponse L H ha H<1:=by
  rw [response_horizon hp ha]
  exact (normalized_response ha).2
theorem actual_horizon_regular {L H:ℝ}(hp:0<H)(ha:2<H^2/L^2):
    DifferentiableAt ℝ (physicalResponse L H ha) H:=
  ((radial_profile_jet ha hp).div_const _).differentiableAt
#print axioms true_original_static
#print axioms response_UV
#print axioms actual_horizon_bound
end AdS5CFT4.Gauge.SphereTensor
