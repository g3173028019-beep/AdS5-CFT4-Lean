import AdS5CFT4.Moduli.D5ThermalLatitudeHessian
import AdS5CFT4.Moduli.D3VolumeTauNoHair
/-! Selected S^4-singlet latitude mode of the fixed-charge D5.
The genuine quadratic worldvolume density gives the static radial
El equation (f u')'=12 u/L² on the actual black D3 exterior.
Under regular-horizon and normalizable UV boundary data, a
monotone real boundary current proves no static zero mode.
This is not the full coupled D5 spectrum or dynamical stability. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal
open Real Set Filter Black
open scoped Topology

def angleMass(L:ℝ):ℝ:=12/L^2
def angleCurrent(L H:ℝ)(u v:ℝ→ℝ)(r:ℝ):ℝ:=u r*lapse L H r*v r

/-- Static quadratic density obtained from the original local
Hessian above, after dividing the positive constant sin³θ L².
The variation is its actual derivative, and the radial Euler
equation follows by the literal product-rule decomposition. -/
def staticDensity(L f u v:ℝ):ℝ:=f*v^2+angleMass L*u^2

theorem actual_static_first_variation(L f u v η ηp:ℝ):
    HasDerivAt (fun t=>staticDensity L f (u+t*η) (v+t*ηp))
      (2*(f*v*ηp+angleMass L*u*η)) 0:=by
  unfold staticDensity
  have A:=((((hasDerivAt_id' (0:ℝ)).mul_const ηp).const_add v).pow 2).const_mul f
  have B:=((((hasDerivAt_id' (0:ℝ)).mul_const η).const_add u).pow 2).const_mul (angleMass L)
  apply (A.add B).congr_deriv
  simp
  ring

theorem actual_static_euler_row{L H r z:ℝ}{u v test testp:ℝ→ℝ}
    (dtest:HasDerivAt test (testp r) r)
    (dflux:HasDerivAt (fun r=>lapse L H r*v r) z r):
    HasDerivAt (fun r=>test r*(lapse L H r*v r))
      (lapse L H r*v r*testp r+angleMass L*u r*test r-
        test r*(angleMass L*u r-z)) r:=by
  apply (dtest.mul dflux).congr_deriv
  ring

theorem actual_exterior_lapse_pos{L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    0<lapse L H r:=by
  have rp:0<r:=Hp.trans hr
  have E:lapse L H r=(r-H)*(r+H)*(r^2+H^2)/(L^2*r^2):=by
    unfold lapse
    field_simp [Lp.ne',rp.ne']
    ring
  rw [E]
  positivity

theorem actual_angle_current_jet{L H r:ℝ}{u v:ℝ→ℝ}
    (du:HasDerivAt u (v r) r)(dv:HasDerivAt (fun r=>lapse L H r*v r) (angleMass L*u r) r):
    HasDerivAt (angleCurrent L H u v) (lapse L H r*(v r)^2+angleMass L*(u r)^2) r:=by
  rw [show angleCurrent L H u v=(fun r=>u r*(lapse L H r*v r)) by
    ext z;unfold angleCurrent;ring]
  apply (du.mul dv).congr_deriv
  ring

theorem actual_static_no_zero_mode{L H:ℝ}(Lp:0<L)(Hp:0<H){u v:ℝ→ℝ}
    (du:∀r>H,HasDerivAt u (v r) r)
    (dv:∀r>H,HasDerivAt (fun r=>lapse L H r*v r) (angleMass L*u r) r)
    (IR:Tendsto (angleCurrent L H u v) (𝓝[>]H) (𝓝 0))
    (UV:Tendsto (angleCurrent L H u v) atTop (𝓝 0)):
    ∀r>H,u r=0:=by
  let D:=fun r=>lapse L H r*(v r)^2+angleMass L*(u r)^2
  have J:∀r>H,HasDerivAt (angleCurrent L H u v) (D r) r:=
    fun r hr=>actual_angle_current_jet (du r hr) (dv r hr)
  have M:∀r>H,0≤D r:=by
    intro r hr
    have p:=actual_exterior_lapse_pos Lp Hp hr
    unfold D angleMass
    positivity
  have Z:=VolumeWarp.vanishing_monotone_flux (VolumeWarp.monotone_current J M) IR UV
  intro r hr
  have E:angleCurrent L H u v=ᶠ[𝓝 r] fun _=>0:=
    (lt_mem_nhds hr).mono (fun z hz=>Z z hz)
  have Y:D r=0:=by rw [←(J r hr).deriv,E.deriv_eq,deriv_const]
  have fp:=actual_exterior_lapse_pos Lp Hp hr
  have A:0≤lapse L H r*(v r)^2:=mul_nonneg fp.le (sq_nonneg _)
  have B:0<angleMass L:=by unfold angleMass;positivity
  have C:angleMass L*(u r)^2=0:=by
    dsimp [D] at Y
    have N:=mul_nonneg B.le (sq_nonneg (u r))
    linarith
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp C).resolve_left B.ne')

theorem actual_regular_horizon_current{L H U V:ℝ}(Lp:0<L)(Hp:0<H){u v:ℝ→ℝ}
    (hu:Tendsto u (𝓝[>]H) (𝓝 U))(hv:Tendsto v (𝓝[>]H) (𝓝 V)):
    Tendsto (angleCurrent L H u v) (𝓝[>]H) (𝓝 0):=by
  have F:ContinuousAt (lapse L H) H:=(lapse_derivative L H Hp).continuousAt
  have Z:lapse L H H=0:=by unfold lapse;field_simp [Hp.ne'];ring
  have E:Tendsto (lapse L H) (𝓝[>]H) (𝓝 (lapse L H H)):=F.continuousWithinAt
  rw [Z] at E
  have T:Tendsto (lapse L H) (𝓝[>]H) (𝓝 0):=E
  unfold angleCurrent
  simpa using (hu.mul T).mul hv

theorem actual_lapseUV{L H:ℝ}(Lp:0<L):
    Tendsto (fun r:ℝ=>lapse L H r/r^2) atTop (𝓝 (1/L^2)):=by
  have I:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have T:=((I.pow 4).const_mul (H^4)).const_sub 1
  have V:=T.div_const (L^2)
  simp only [zero_pow (by decide:4≠0),mul_zero,sub_zero] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  unfold lapse
  field_simp [show r≠0 from (zero_lt_one.trans hr).ne',Lp.ne']

theorem actual_normalizable_UV_current{L H U V:ℝ}(Lp:0<L){u v:ℝ→ℝ}
    (hu:Tendsto (fun r=>r^4*u r) atTop (𝓝 U))
    (hv:Tendsto (fun r=>r^5*v r) atTop (𝓝 V)):
    Tendsto (angleCurrent L H u v) atTop (𝓝 0):=by
  have J:=((hu.mul hv).mul (actual_lapseUV (H:=H) Lp)).mul
    ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 7)
  simp only [zero_pow (by decide:7≠0),mul_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  unfold angleCurrent
  field_simp [show r≠0 from (zero_lt_one.trans hr).ne']

theorem actual_regular_normalizable_no_static_latitude{L H U0 V0 U1 V1:ℝ}
    (Lp:0<L)(Hp:0<H){u v:ℝ→ℝ}
    (du:∀r>H,HasDerivAt u (v r) r)
    (dv:∀r>H,HasDerivAt (fun r=>lapse L H r*v r) (angleMass L*u r) r)
    (hu:Tendsto u (𝓝[>]H) (𝓝 U0))(hv:Tendsto v (𝓝[>]H) (𝓝 V0))
    (uv:Tendsto (fun r=>r^4*u r) atTop (𝓝 U1))
    (vv:Tendsto (fun r=>r^5*v r) atTop (𝓝 V1)):
    ∀r>H,u r=0:=
  actual_static_no_zero_mode Lp Hp du dv
    (actual_regular_horizon_current Lp Hp hu hv) (actual_normalizable_UV_current Lp uv vv)

#print axioms actual_static_first_variation
#print axioms actual_static_euler_row
#print axioms actual_angle_current_jet
#print axioms actual_regular_horizon_current
#print axioms actual_normalizable_UV_current
#print axioms actual_regular_normalizable_no_static_latitude
end AdS5CFT4.Moduli.D5Thermal
