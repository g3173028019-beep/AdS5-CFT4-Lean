import AdS5CFT4.Gauge.AxionScreenGeometry
/-! Genuine static separated axion equation on the physical black D3 metric.
No assumed dimensionless Sturm--Liouville equation: actual coordinate
chain derivatives and densitized current components give that equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Filter Set AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear
open scoped Topology

def mode(L H m:ℝ)(f:ℝ→ℝ)(r x:ℝ):ℝ:=exp (m*H/L^2*x)*f (H/r)
def rFlux(L H m:ℝ)(d:ℝ→ℝ)(r x:ℝ):ℝ:=
    area L r*lapse L H r*(-((H/r)^2/H))*exp (m*H/L^2*x)*d (H/r)
def xFlux(L H m:ℝ)(f:ℝ→ℝ)(r x:ℝ):ℝ:=
    area L r*(L/r)^2*(m*H/L^2)*exp (m*H/L^2*x)*f (H/r)

theorem mode_r_jet {L H r:ℝ}(Hp:0<H)(rp:0<r)(m x:ℝ){f:ℝ→ℝ}{d:ℝ}
    (F:HasDerivAt f d (H/r)):
    HasDerivAt (fun q=>mode L H m f q x) (exp (m*H/L^2*x)*d*(-((H/r)^2/H))) r:=by
  convert (F.comp r (inverse_radial_jet Hp rp)).const_mul (exp (m*H/L^2*x)) using 1
  · rfl
  · ring

theorem mode_x_jet(L H r m x:ℝ)(f:ℝ→ℝ):
    HasDerivAt (mode L H m f r) ((m*H/L^2)*exp (m*H/L^2*x)*f (H/r)) x:=by
  have E:=((hasDerivAt_id' x).const_mul (m*H/L^2)).exp
  convert E.mul_const (f (H/r)) using 1 <;>first | rfl | ring

theorem actual_r_flux {L H r:ℝ}(Hp:0<H)(rp:0<r)(m x:ℝ)(f d:ℝ→ℝ)
    (F:HasDerivAt f (d (H/r)) (H/r)):
    rFlux L H m d r x=area L r*lapse L H r*deriv (fun q=>mode L H m f q x) r:=by
  rw [(mode_r_jet Hp rp m x F).deriv,rFlux];ring

theorem actual_x_flux(L H r m x:ℝ)(f:ℝ→ℝ):
    xFlux L H m f r x=area L r*(L/r)^2*deriv (mode L H m f r) x:=by
  rw [(mode_x_jet L H r m x f).deriv,xFlux];ring

theorem rflux_compact {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(m x:ℝ)(d:ℝ→ℝ):
    rFlux L H m d r x= -(H^4/L^5)*exp (m*H/L^2*x)*(p (H/r)*d (H/r)):=by
  have hu:0<H/r:=div_pos Hp rp
  have E:=actual_radial_current Lp Hp hu (d (H/r))
  have F:H/(H/r)=r:=by field_simp [Hp.ne',rp.ne']
  rw [F] at E
  unfold rFlux
  linear_combination exp (m*H/L^2*x)*E

theorem rflux_jet {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(m x:ℝ)(d:ℝ→ℝ){q:ℝ}
    (G:HasDerivAt (fun u=>p u*d u) q (H/r)):
    HasDerivAt (fun r=>rFlux L H m d r x) (H^3/L^5*(H/r)^2*exp (m*H/L^2*x)*q) r:=by
  have D:HasDerivAt (fun r=>-(H^4/L^5)*exp (m*H/L^2*x)*(p (H/r)*d (H/r)))
      (H^3/L^5*(H/r)^2*exp (m*H/L^2*x)*q) r:=by
    convert (G.comp r (inverse_radial_jet Hp rp)).const_mul (-(H^4/L^5)*exp (m*H/L^2*x)) using 1
    · rfl
    · field_simp [Hp.ne',Lp.ne',rp.ne'] <;>ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds rp] with s hs
  exact rflux_compact Lp Hp hs m x d

theorem xflux_jet {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(m x:ℝ)(f:ℝ→ℝ):
    HasDerivAt (xFlux L H m f r) (H^3/L^5*(H/r)^2*exp (m*H/L^2*x)*(m^2*w (H/r)*f (H/r))) x:=by
  have E:=((hasDerivAt_id' x).const_mul (m*H/L^2)).exp
  have C:=E.const_mul (area L r*(L/r)^2*(m*H/L^2))
  have A:=C.mul_const (f (H/r))
  convert A using 1
  · rfl
  · unfold area w;field_simp [Lp.ne',Hp.ne',rp.ne'] <;>ring

theorem original_KG {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(m x:ℝ)(f d:ℝ→ℝ){q:ℝ}
    (G:HasDerivAt (fun u=>p u*d u) q (H/r)):
    deriv (fun r=>rFlux L H m d r x) r+deriv (xFlux L H m f r) x=0 ↔
    q + m^2*w (H/r)*f (H/r)=0:=by
  rw [(rflux_jet Lp Hp rp m x d G).deriv,(xflux_jet Lp Hp rp m x f).deriv]
  rw [←mul_add]
  have H0:0<H^3/L^5*(H/r)^2*exp (m*H/L^2*x):=by positivity
  simpa [H0.ne'] using (mul_eq_zero (a:=H^3/L^5*(H/r)^2*exp (m*H/L^2*x)) (b:=q+m^2*w (H/r)*f (H/r)))
#print axioms actual_r_flux
#print axioms original_KG
end AdS5CFT4.Gauge.AxionScreen
