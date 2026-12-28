import AdS5CFT4.Gauge.FLRWPureMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Exact flat-FLRW boundary chart of planar AdS5 black brane in
dimensionless radius/time (L factored out, μ fixed). The physical
mass parameter appears in the actual chart scale A². A regular
static-coordinate patch requires F(r)>0, z>0,A>0; local time
integrability and field readout are distinguished from existence
through coordinate caustics or event/apparent horizons. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

def quarticCoeff(μ a v:ℝ):ℝ:=(v^4+4*μ)/(16*a^2)
def scaleSq(μ a v z:ℝ):ℝ:=a^2-v^2*z^2/2+quarticCoeff μ a v*z^4
def blackScale(μ a v z:ℝ):ℝ:=sqrt (scaleSq μ a v z)
def blackNumerator(μ a v w z:ℝ):ℝ:=
  a-w*z^2/2+(v^2*w/(8*a^2)-quarticCoeff μ a v/a)*z^4
def blackLapse(μ a v w z:ℝ):ℝ:=blackNumerator μ a v w z/blackScale μ a v z
def blackRadius(μ a v z:ℝ):ℝ:=blackScale μ a v z/z
def blackRadialJet(μ a v z:ℝ):ℝ:=(-a^2+quarticCoeff μ a v*z^4)/(z^2*blackScale μ a v z)
def staticLapse(μ r:ℝ):ℝ:=r^2-μ/r^2

theorem scaleSq_z_jet(μ a v z:ℝ):
    HasDerivAt (scaleSq μ a v) (-v^2*z+4*quarticCoeff μ a v*z^3) z:=by
  unfold scaleSq
  have A:=(((hasDerivAt_id' z).pow 2).const_mul (v^2)).div_const 2
  have B:=((hasDerivAt_id' z).pow 4).const_mul (quarticCoeff μ a v)
  apply (((hasDerivAt_const z (a^2)).fun_sub A).fun_add B).congr_deriv
  ring

theorem quartic_time_jet(μ:ℝ){a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>quarticCoeff μ (a t) (v t))
      (2*v t*((v t)^2*w/(8*(a t)^2)-quarticCoeff μ (a t) (v t)/a t)) t:=by
  unfold quarticCoeff
  have D:=((dv.pow 4).add_const (4*μ)).fun_div ((da.pow 2).const_mul 16)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ ap))
  change HasDerivAt (fun y=>((v y)^4+4*μ)/(16*(a y)^2)) _ t at D
  apply D.congr_deriv
  simp only [Pi.pow_apply]
  field_simp [ap]
  ring

theorem scaleSq_time_jet(μ z:ℝ){a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>scaleSq μ (a t) (v t) z) (2*v t*blackNumerator μ (a t) (v t) w z) t:=by
  unfold scaleSq blackNumerator
  have A:=((dv.pow 2).mul_const (z^2)).div_const 2
  have B:=(quartic_time_jet μ ap da dv).mul_const (z^4)
  apply (((da.pow 2).fun_sub A).fun_add B).congr_deriv
  ring

theorem blackScale_sq {μ a v z:ℝ}(pos:0<scaleSq μ a v z):
    blackScale μ a v z^2=scaleSq μ a v z:=Real.sq_sqrt pos.le
theorem blackScale_pos {μ a v z:ℝ}(pos:0<scaleSq μ a v z):0<blackScale μ a v z:=sqrt_pos.mpr pos

theorem actual_blackRadius_z {μ a v z:ℝ}(pos:0<scaleSq μ a v z)(zn:z≠0):
    HasDerivAt (blackRadius μ a v) (blackRadialJet μ a v z) z:=by
  have D:HasDerivAt (blackScale μ a v) _ z:=(scaleSq_z_jet μ a v z).sqrt pos.ne'
  unfold blackRadius blackRadialJet
  apply (D.fun_div (hasDerivAt_id' z) zn).congr_deriv
  have sn:0<blackScale μ a v z:=blackScale_pos pos
  simp only [mul_one]
  change ((-v^2*z+4*quarticCoeff μ a v*z^3)/(2*blackScale μ a v z)*z-blackScale μ a v z)/
    z^2=(-a^2+quarticCoeff μ a v*z^4)/(z^2*blackScale μ a v z)
  field_simp [sn.ne',zn]
  rw [blackScale_sq pos]
  unfold scaleSq
  ring

theorem actual_blackRadius_time(μ z:ℝ){a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)
    (pos:0<scaleSq μ (a t) (v t) z)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>blackRadius μ (a t) (v t) z)
      (v t*blackLapse μ (a t) (v t) w z/z) t:=by
  have D:=((scaleSq_time_jet μ z ap da dv).sqrt pos.ne').div_const z
  apply D.congr_deriv
  unfold blackLapse blackScale
  ring

theorem radial_square_identity {μ a v z:ℝ}(ap:a≠0)(zn:z≠0)(pos:0<scaleSq μ a v z):
    blackRadialJet μ a v z^2=(staticLapse μ (blackRadius μ a v z)+v^2)/z^2:=by
  have sn:0<blackScale μ a v z:=blackScale_pos pos
  unfold blackRadialJet staticLapse blackRadius
  field_simp [zn,sn.ne']
  rw [show blackScale μ a v z^4=(blackScale μ a v z^2)^2 by ring,blackScale_sq pos]
  unfold scaleSq quarticCoeff
  field_simp [ap]
  ring

#print axioms actual_blackRadius_z
#print axioms actual_blackRadius_time
#print axioms radial_square_identity
end AdS5CFT4.Gauge.FLRW
