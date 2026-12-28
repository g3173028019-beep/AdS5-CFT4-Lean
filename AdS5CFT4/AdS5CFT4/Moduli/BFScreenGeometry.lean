import AdS5CFT4.Gauge.AxionScreenEquation
import AdS5CFT4.Gauge.RNScalar20PrimeMass
/-! Neutral black-AdS5 static 20′ BF-bound scalar spatial
screening, with the original densitized KG including the
independently measured m²L²=−4. Reuse the actual EF metric
and static coordinate chain jets from the massless axion,
but retain the BF mass term, which changes the variational
domain and the endpoint subtraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFScreen
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Gauge.AxionScreen AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.RNScalar
def f(z:ℝ):ℝ:=1-z^4
def physicalDensity(L H r X dr dx:ℝ):ℝ:=originalDensity L H r dr dx+
  area L r*massSquared L*X^2
def core(Y:ℝ→ℝ)(z:ℝ):ℝ:=z^2*Y z
def coreJet(Y D:ℝ→ℝ)(z:ℝ):ℝ:=2*z*Y z+z^2*D z
def bare(z y d:ℝ):ℝ:=f z/z*(2*y+z*d)^2-4/z*y^2
def reg(z y d:ℝ):ℝ:=z*f z*d^2+4*z^3*y^2
def wt(z y:ℝ):ℝ:=z*y^2
def flux(Y D:ℝ→ℝ)(z:ℝ):ℝ:=z*f z*D z

theorem actual_BF_density{L H z:ℝ}(Lp:0<L)(Hp:0<H)(zp:0<z)(y d k:ℝ):
    H/z^2*physicalDensity L H (H/z) (z^2*y) (-(z^2/H)*(2*z*y+z^2*d)) ((H/L^2)*(k*z^2*y))=
      H^4/L^5*(bare z y d+k^2*wt z y):=by
  unfold physicalDensity
  have E:=exact_compact_action Lp Hp zp (2*z*y+z^2*d) (k*z^2*y)
  rw [mul_add,E]
  unfold area massSquared bare wt f p w
  field_simp [Lp.ne',Hp.ne',zp.ne'] <;>ring

theorem actual_KG{L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(m x:ℝ)(Y D:ℝ→ℝ){q:ℝ}
    (G:HasDerivAt (fun u=>p u*D u) q (H/r)):
    deriv (fun r=>rFlux L H m D r x) r+
      deriv (xFlux L H m Y r) x-area L r*massSquared L*mode L H m Y r x=0 ↔
      q+m^2*w (H/r)*Y (H/r)+4/(H/r)^5*Y (H/r)=0:=by
  rw [(rflux_jet Lp Hp rp m x D G).deriv,(xflux_jet Lp Hp rp m x Y).deriv]
  have F: area L r*massSquared L*mode L H m Y r x=
      -(H^3/L^5*(H/r)^2*exp (m*H/L^2*x))*(4/(H/r)^5*Y (H/r)):=by
    unfold area massSquared Gauge.AxionScreen.mode
    field_simp [Lp.ne',Hp.ne',rp.ne'] <;>ring
  rw [F,←mul_add,neg_mul,sub_neg_eq_add,←mul_add]
  have K:0<H^3/L^5*(H/r)^2*exp (m*H/L^2*x):=by positivity
  simp [K.ne']

theorem actual_core_jet{Y D:ℝ→ℝ}{z:ℝ}(E:HasDerivAt Y (D z) z):
    HasDerivAt (core Y) (coreJet Y D z) z:=by
  unfold core coreJet
  convert ((hasDerivAt_id' z).pow 2).mul E using 1
  simp only [Pi.pow_apply]
  norm_num <;>ring

theorem actual_flux_derivative{Y D:ℝ→ℝ}{z q:ℝ}(zp:0<z)(E:HasDerivAt Y (D z) z)
    (F:HasDerivAt (flux Y D) q z):
    HasDerivAt (fun u=>p u*coreJet Y D u) (q/z^2-4*z*Y z-4/z^3*Y z) z:=by
  have Z:=hasDerivAt_id' z
  have A:=((((Z.pow 4).const_sub 1).const_mul 2).mul E).div (Z.pow 2) (pow_ne_zero _ zp.ne')
  have B:=F.div (Z.pow 2) (pow_ne_zero _ zp.ne')
  have C:=A.add B
  have EV:(fun u=>p u*coreJet Y D u)=ᶠ[𝓝 z]
      (fun u=>2*(1-u^4)*Y u/u^2+flux Y D u/u^2):=by
    filter_upwards [Ioi_mem_nhds zp] with u hu
    have u0:0<u:=hu
    unfold p coreJet flux f
    field_simp [u0.ne'] <;>ring
  apply (C.congr_of_eventuallyEq EV).congr_deriv
  unfold flux f
  simp only [Pi.pow_apply,Pi.mul_apply]
  norm_num
  field_simp [zp.ne'] <;>ring

theorem compact_BF_ODE{Y D:ℝ→ℝ}{z q m:ℝ}(zp:0<z)(E:HasDerivAt Y (D z) z)
    (F:HasDerivAt (flux Y D) q z):
    deriv (fun u=>p u*coreJet Y D u) z +m^2*w z*core Y z+4/z^5*core Y z=0 ↔
      q-4*z^3*Y z+m^2*z*Y z=0:=by
  rw [(actual_flux_derivative zp E F).deriv]
  unfold w core
  rw [show q/z^2-4*z*Y z-4/z^3*Y z+m^2*(1/z^3)*(z^2*Y z)+4/z^5*(z^2*Y z)=(q-4*z^3*Y z+m^2*z*Y z)/z^2 by field_simp [zp.ne'] <;>ring]
  simp [div_eq_zero_iff,pow_ne_zero 2 zp.ne']

#print axioms actual_BF_density
#print axioms actual_KG
#print axioms compact_BF_ODE
end AdS5CFT4.Moduli.BFScreen
