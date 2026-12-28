import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
/-! Exact Fefferman--Graham pure AdS5 chart with flat FLRW
boundary -dt²+a(t)² d⃗x², not just a z-series. In Poincare
coordinates (u,T,⃗x) the same metric is L²/u²(du²−dT²+d⃗x²).
For regular a>0 and chosen z patch, explicit
u=z/A, T=η(t)−(a′/2a)z²/A, η′=1/a,
A=a−z²a′²/(4a), N=1−z²(2aa″−a′²)/(4a²).
All four Jacobian entries are literal real derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

def c(a v:ℝ):ℝ:=v^2/(4*a)
def scale(a v z:ℝ):ℝ:=a-c a v*z^2
def scalePlus(a v z:ℝ):ℝ:=a+c a v*z^2
def lapse(a v w z:ℝ):ℝ:=1-(2*a*w-v^2)*z^2/(4*a^2)
def radial(a v z:ℝ):ℝ:=z/scale a v z
def clockCoord(a v η z:ℝ):ℝ:=η-(v/(2*a))*z^2/scale a v z

theorem scale_z_jet(a v z:ℝ):HasDerivAt (scale a v) (-2*c a v*z) z:=by
  unfold scale
  have Q:=((hasDerivAt_id' z).pow 2).const_mul (c a v)
  apply ((hasDerivAt_const z a).fun_sub Q).congr_deriv
  ring

theorem scale_time_jet {a v:ℝ→ℝ}{t w z:ℝ}(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>scale (a t) (v t) z) (v t*lapse (a t) (v t) w z) t:=by
  unfold scale c lapse
  have D:=((dv.pow 2).div (da.const_mul 4) (mul_ne_zero (by norm_num) ap)).mul_const (z^2)
  apply (da.fun_sub D).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [ap] <;>ring

theorem radial_z_jet {a v z:ℝ}(sn:scale a v z≠0):
    HasDerivAt (radial a v) (scalePlus a v z/(scale a v z)^2) z:=by
  unfold radial
  apply ((hasDerivAt_id' z).fun_div (scale_z_jet a v z) sn).congr_deriv
  unfold scale scalePlus
  ring

theorem radial_time_jet {a v:ℝ→ℝ}{t w z:ℝ}(ap:a t≠0)(sn:scale (a t) (v t) z≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>radial (a t) (v t) z)
      (-z*v t*lapse (a t) (v t) w z/(scale (a t) (v t) z)^2) t:=by
  unfold radial
  apply ((hasDerivAt_const t z).fun_div (scale_time_jet ap da dv) sn).congr_deriv
  ring

theorem clock_z_jet {a v η z:ℝ}(an:a≠0)(sn:scale a v z≠0):
    HasDerivAt (clockCoord a v η) (-v*z/(scale a v z)^2) z:=by
  unfold clockCoord
  have D:=((hasDerivAt_id' z).pow 2).const_mul (v/(2*a))
  apply ((hasDerivAt_const z η).fun_sub (D.fun_div (scale_z_jet a v z) sn)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [an,sn]
  unfold scale c
  field_simp [an] <;>ring

theorem clock_time_jet {a v η:ℝ→ℝ}{t w z:ℝ}(ap:a t≠0)(sn:scale (a t) (v t) z≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t)(dη:HasDerivAt η (1/a t) t):
    HasDerivAt (fun t=>clockCoord (a t) (v t) (η t) z)
      (scalePlus (a t) (v t) z*lapse (a t) (v t) w z/(scale (a t) (v t) z)^2) t:=by
  unfold clockCoord
  have D:=(dv.fun_div (da.const_mul 2) (mul_ne_zero (by norm_num) ap)).mul_const (z^2)
  apply (dη.fun_sub (D.fun_div (scale_time_jet ap da dv) sn)).congr_deriv
  field_simp [ap,sn]
  unfold scale scalePlus lapse c
  field_simp [ap] <;>ring

#print axioms radial_z_jet
#print axioms radial_time_jet
#print axioms clock_z_jet
#print axioms clock_time_jet
end AdS5CFT4.Gauge.FLRW
