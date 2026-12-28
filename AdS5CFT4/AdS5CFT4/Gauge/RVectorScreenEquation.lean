import AdS5CFT4.Gauge.RVectorScreenGeometry
/-! Literal static Maxwell equation of a transverse R-source on the
neutral EF background. The coordinate mode is A_x⁰=exp(M x²) f(H/r),
with F=dA, zero time derivatives, no other polarization. This is a
spatial imaginary-momentum eigenproblem, not a real-time QNM. -/
noncomputable section
namespace AdS5CFT4.Gauge.RVectorScreen
open Real Filter Set AdS5CFT4.Moduli.Black
open scoped Topology

def mode(L H m:ℝ)(f:ℝ→ℝ)(r x:ℝ):ℝ:=exp (m*H/L^2*x)*f (H/r)
def rFlux(L H m:ℝ)(d:ℝ→ℝ)(r x:ℝ):ℝ:=
  r/L*lapse L H r*(-((H/r)^2/H))*exp (m*H/L^2*x)*d (H/r)
def xFlux(L H m:ℝ)(f:ℝ→ℝ)(r x:ℝ):ℝ:=
  L/r*(m*H/L^2)*exp (m*H/L^2*x)*f (H/r)

theorem mode_r_jet {L H r:ℝ}(hp:0<H)(rp:0<r)(m x:ℝ){f:ℝ→ℝ}{d:ℝ}
    (F:HasDerivAt f d (H/r)):
    HasDerivAt (fun q=>mode L H m f q x) (exp (m*H/L^2*x)*d*(-((H/r)^2/H))) r:=by
  convert (F.comp r (AxionScreen.inverse_radial_jet hp rp)).const_mul (exp (m*H/L^2*x)) using 1
  · rfl
  · ring

theorem mode_x_jet(L H r m x:ℝ)(f:ℝ→ℝ):
    HasDerivAt (mode L H m f r) ((m*H/L^2)*exp (m*H/L^2*x)*f (H/r)) x:=by
  have E:=((hasDerivAt_id' x).const_mul (m*H/L^2)).exp
  convert E.mul_const (f (H/r)) using 1 <;>first | rfl | ring

theorem original_currents {L H r:ℝ}(hl:0<L)(hp:0<H)(rp:0<r)
    (m x:ℝ)(f d:ℝ→ℝ)(F:HasDerivAt f (d (H/r)) (H/r)):
    density L H r (deriv (fun q=>mode L H m f q x) r) (deriv (mode L H m f r) x) .r (.x 0)=rFlux L H m d r x ∧
    density L H r (deriv (fun q=>mode L H m f q x) r) (deriv (mode L H m f r) x) (.x 2) (.x 0)=xFlux L H m f r x:=by
  rw [(mode_r_jet hp rp m x F).deriv,(mode_x_jet L H r m x f).deriv]
  obtain ⟨A,B,_⟩:=actual_maxwell_rows hl rp
    (exp (m*H/L^2*x)*d (H/r)*(-( (H/r)^2/H)))
    (m*H/L^2*exp (m*H/L^2*x)*f (H/r))
  rw [A,B];unfold rFlux xFlux;constructor <;>ring

theorem rflux_compact {L H r:ℝ}(hl:0<L)(hp:0<H)(rp:0<r)(m x:ℝ)(d:ℝ→ℝ):
    rFlux L H m d r x= -(H^2/L^3)*exp (m*H/L^2*x)*(p (H/r)*d (H/r)):=by
  have E:=compact_radial hl hp (div_pos hp rp) (d (H/r))
  have F:H/(H/r)=r:=by field_simp [hp.ne',rp.ne']
  rw [F] at E
  unfold rFlux
  linear_combination exp (m*H/L^2*x)*E

theorem rflux_jet {L H r:ℝ}(hl:0<L)(hp:0<H)(rp:0<r)(m x:ℝ)(d:ℝ→ℝ){q:ℝ}
    (G:HasDerivAt (fun u=>p u*d u) q (H/r)):
    HasDerivAt (fun r=>rFlux L H m d r x) (H/L^3*(H/r)^2*exp (m*H/L^2*x)*q) r:=by
  have D:HasDerivAt (fun r=>-(H^2/L^3)*exp (m*H/L^2*x)*(p (H/r)*d (H/r)))
      (H/L^3*(H/r)^2*exp (m*H/L^2*x)*q) r:=by
    convert (G.comp r (AxionScreen.inverse_radial_jet hp rp)).const_mul (-(H^2/L^3)*exp (m*H/L^2*x)) using 1
    · rfl
    · field_simp [hp.ne',hl.ne',rp.ne'] <;>ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds rp] with s hs
  exact rflux_compact hl hp hs m x d

theorem xflux_jet {L H r:ℝ}(hl:0<L)(hp:0<H)(rp:0<r)(m x:ℝ)(f:ℝ→ℝ):
    HasDerivAt (xFlux L H m f r) (H/L^3*(H/r)^2*exp (m*H/L^2*x)*(m^2*w (H/r)*f (H/r))) x:=by
  have E:=((hasDerivAt_id' x).const_mul (m*H/L^2)).exp
  have A:=(E.const_mul (L/r*(m*H/L^2))).mul_const (f (H/r))
  convert A using 1
  · rfl
  · unfold w;field_simp [hl.ne',hp.ne',rp.ne'] <;>ring

theorem actual_Maxwell {L H r:ℝ}(hl:0<L)(hp:0<H)(rp:0<r)(m x:ℝ)(f d:ℝ→ℝ){q:ℝ}
    (G:HasDerivAt (fun u=>p u*d u) q (H/r)):
    deriv (fun r=>rFlux L H m d r x) r+deriv (xFlux L H m f r) x=0 ↔
    q+m^2*w (H/r)*f (H/r)=0:=by
  rw [(rflux_jet hl hp rp m x d G).deriv,(xflux_jet hl hp rp m x f).deriv,←mul_add]
  have H0:0<H/L^3*(H/r)^2*exp (m*H/L^2*x):=by positivity
  simpa [H0.ne'] using (mul_eq_zero (a:=H/L^3*(H/r)^2*exp (m*H/L^2*x)) (b:=q+m^2*w (H/r)*f (H/r)))
#print axioms original_currents
#print axioms actual_Maxwell
end AdS5CFT4.Gauge.RVectorScreen
