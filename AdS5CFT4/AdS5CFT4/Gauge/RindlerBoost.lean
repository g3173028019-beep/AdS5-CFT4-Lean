import AdS5CFT4.Gauge.RindlerHyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Genuine R^{1,1} boost factor and independent induced metric.
In the AdS5 hyperboloid the boost radius is √(r²−L²), not r. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real
abbrev BAmbient:=Fin 2→ℝ
def boostQuad (X:BAmbient):ℝ:= -(X 0)^2+(X 1)^2
def boostEmbed (R t:ℝ):BAmbient:=![R*sinh t,R*cosh t]
def boostJet(R t a b:ℝ):BAmbient:=![a*sinh t+R*cosh t*b,a*cosh t+R*sinh t*b]
theorem boost_point (R t:ℝ):boostQuad (boostEmbed R t)=R^2:=by
  simp [boostQuad,boostEmbed]
  linear_combination R^2*cosh_sq_sub_sinh_sq t
theorem actual_boost_jet {R T:ℝ→ℝ}{v a b:ℝ}
    (H:HasDerivAt R a v)(J:HasDerivAt T b v):
    HasDerivAt (fun u=>boostEmbed (R u) (T u)) (boostJet (R v) (T v) a b) v:=by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [boostEmbed,boostJet,mul_comm,mul_left_comm] using H.fun_mul ((hasDerivAt_sinh (T v)).comp v J)
  · simpa [boostEmbed,boostJet,mul_comm,mul_left_comm] using H.fun_mul ((hasDerivAt_cosh (T v)).comp v J)
theorem boost_norm(R t a b:ℝ):boostQuad (boostJet R t a b)=a^2-R^2*b^2:=by
  simp [boostQuad,boostJet]
  linear_combination (a^2-R^2*b^2)*cosh_sq_sub_sinh_sq t
theorem true_boost_pullback {R T:ℝ→ℝ}{v a b:ℝ}
    (H:HasDerivAt R a v)(J:HasDerivAt T b v):
    boostQuad (deriv (fun u=>boostEmbed (R u) (T u)) v)=a^2-(R v)^2*b^2:=by
  rw [(actual_boost_jet H J).deriv,boost_norm]
def boostRadius(L r:ℝ):ℝ:=sqrt (r^2-L^2)
theorem radicand_pos {L r:ℝ}(lp:0<L)(rp:L<r):0<r^2-L^2:=by
  nlinarith [mul_pos (sub_pos.mpr rp) (show 0<r+L by linarith)]
theorem radius_pos {L r:ℝ}(lp:0<L)(rp:L<r):0<boostRadius L r:=sqrt_pos.mpr (radicand_pos lp rp)
theorem radius_sq {L r:ℝ}(lp:0<L)(rp:L<r):(boostRadius L r)^2=r^2-L^2:=sq_sqrt (radicand_pos lp rp).le
theorem actual_radius_jet {L v a:ℝ}{r:ℝ→ℝ}(lp:0<L)(rp:L<r v)(R:HasDerivAt r a v):
    HasDerivAt (fun u=>boostRadius L (r u)) (r v*a/boostRadius L (r v)) v:=by
  unfold boostRadius
  apply (((R.pow 2).sub_const (L^2)).sqrt (radicand_pos lp rp).ne').congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(sqrt_pos.mpr (radicand_pos lp rp)).ne'] <;>ring
def lapse(L r:ℝ):ℝ:=(r^2-L^2)/L^2
theorem wedge_hyperboloid {L r:ℝ}(lp:0<L)(rp:L<r)(s y z t:ℝ):
    hQuad (hEmbed r s y z)+boostQuad (boostEmbed (boostRadius L r) (t/L))= -L^2:=by
  rw [hyperbolic_point,boost_point,radius_sq lp rp];ring
theorem true_wedge_pullback {L v a b c d e:ℝ}{r t s y z:ℝ→ℝ}(lp:0<L)(rp:L<r v)
    (R:HasDerivAt r a v)(T:HasDerivAt t b v)(S:HasDerivAt s c v)
    (Y:HasDerivAt y d v)(Z:HasDerivAt z e v):
    hQuad (deriv (fun u=>hEmbed (r u) (s u) (y u) (z u)) v)+
      boostQuad (deriv (fun u=>boostEmbed (boostRadius L (r u)) (t u/L)) v)=
      -(lapse L (r v))*b^2+a^2/lapse L (r v)+(r v)^2*(c^2+(exp (s v))^2*(d^2+e^2)):=by
  rw [true_h_pullback R S Y Z,true_boost_pullback (actual_radius_jet lp rp R) (T.div_const L)]
  change _ + ((r v*a/boostRadius L (r v))^2-(boostRadius L (r v))^2*(b/L)^2)=_
  rw [div_pow,radius_sq lp rp]
  unfold lapse
  field_simp [lp.ne',(radicand_pos lp rp).ne'] <;>ring
#print axioms true_boost_pullback
#print axioms wedge_hyperboloid
#print axioms true_wedge_pullback
end AdS5CFT4.Gauge.Rindler
