import AdS5CFT4.Gauge.R4TrailingFrame
import AdS5CFT4.Localization.BlackStringInvariant
/-! Independent check of the supplied dilaton correction using the
actual W⁴ invariant on the leading black-D3 product. The physical
linear dilaton equation (GKT hep-th/9805156v4 (40)) is
□φ1=(3/2)L⁶ W for dimensionless γ. The original radial metric flux,
regular boundary condition and true derivative are evaluated below.
No assertion of the full corrected ten-dimensional Einstein solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Trailing
open Real Filter Set
open AdS5CFT4.Moduli.Black
open scoped Topology

def dilR(H r:ℝ):ℝ:=dil (y H r)
def dilD(H r:ℝ):ℝ:=45/2*(y H r+(y H r)^2+(y H r)^3)/r
theorem y_jet(H:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (y H) (-4*y H r/r) r:=by
  unfold y
  apply ((hasDerivAt_const r (H^4)).fun_div ((hasDerivAt_id' r).pow 4) (pow_ne_zero _ hr.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hr.ne'] <;>ring
theorem dil_jet(H:ℝ){r:ℝ}(hr:0<r):HasDerivAt (dilR H) (dilD H r) r:=by
  have Y:=y_jet H hr
  have D:=((Y.add ((Y.pow 2).div_const 2)).add ((Y.pow 3).div_const 3)).const_mul (-(45/8))
  convert D using 1
  · funext t;unfold dilR dil;simp only [Pi.pow_apply,Pi.add_apply] <;>ring
  · unfold dilD
    ring

/-- Common 1/L³ factor in √|g| cancels in □. -/
def flux(L H r:ℝ):ℝ:=r^3*lapse L H r*deriv (dilR H) r
def fluxClosed(L H r:ℝ):ℝ:=45/(2*L^2)*(H^4-H^16/r^12)
theorem actual_flux {L H r:ℝ}(hl:0<L)(hr:0<r):
    flux L H r=fluxClosed L H r:=by
  rw [flux,(dil_jet H hr).deriv]
  unfold lapse dilD y fluxClosed
  field_simp [hl.ne',hr.ne'] <;>ring

theorem actual_dilaton_box {L H r:ℝ}(hl:0<L)(hH:0<H)(hr:H<r):
    deriv (flux L H) r/r^3=(3/2)*L^6*AdS5CFT4.Localization.BlackStringInvariant.W L H r:=by
  have rp:=hH.trans hr
  have E:flux L H=ᶠ[𝓝 r]fluxClosed L H:=(eventually_gt_nhds rp).mono (fun s hs=>actual_flux hl hs)
  have D:HasDerivAt (fluxClosed L H) (270*H^16/(L^2*r^13)) r:=by
    unfold fluxClosed
    apply (((hasDerivAt_const r (H^16)).fun_div ((hasDerivAt_id' r).pow 12)
      (pow_ne_zero _ rp.ne')).const_sub (H^4) |>.const_mul (45/(2*L^2))).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [hl.ne',rp.ne'] <;>ring
  rw [E.deriv_eq,D.deriv,AdS5CFT4.Localization.BlackStringInvariant.actual hl hH.le hr]
  field_simp [hl.ne',rp.ne'] <;>ring

theorem horizon_regular {L H:ℝ}(hl:0<L)(hH:0<H):
    dilR H H= -(165/16) ∧ flux L H H=0:=by
  rw [actual_flux hl hH]
  unfold dilR
  rw [y_at_horizon hH]
  constructor
  · norm_num [dil]
  · unfold fluxClosed;field_simp [hl.ne',hH.ne'];ring

theorem uv_dilaton(H:ℝ):Tendsto (dilR H) atTop (𝓝 0):=by
  have V:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have Y:Tendsto (y H) atTop (𝓝 0):=by
    unfold y
    have T: Tendsto (fun r:ℝ=>H^4*(r⁻¹)^4) atTop (𝓝 0):=by simpa using (V.pow 4).const_mul (H^4)
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    ring
  have C:Continuous dil:=by unfold dil;fun_prop
  change Tendsto (dil ∘ y H) atTop (𝓝 0)
  simpa [dil] using C.continuousAt.tendsto.comp Y

#print axioms actual_flux
#print axioms actual_dilaton_box
#print axioms horizon_regular
#print axioms uv_dilaton
end AdS5CFT4.Gauge.R4Trailing
