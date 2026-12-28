import AdS5CFT4.Gauge.FLRWBlackClockJets
/-! Actual integrability test for the static Schwarzschild time
one-form in a regular flat-FLRW FG chart. The two mixed partials
coincide by independently derived radius/lapse jets. Classical
local exactness of a C¹ closed one-form on a small simply connected
patch then supplies a local clock; no global clock or traversal
through F=0 or lapse zeros is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

theorem actual_clockZ_time(μ z:ℝ){a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)(zn:z≠0)
    (pos:0<scaleSq μ (a t) (v t) z)
    (fn:staticLapse μ (blackRadius μ (a t) (v t) z)≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>clockZ μ (a t) (v t) z)
      (-w/(z*staticLapse μ (blackRadius μ (a t) (v t) z))+
       (v t)^2*blackLapse μ (a t) (v t) w z*staticSlope μ (blackRadius μ (a t) (v t) z)/
        (z^2*(staticLapse μ (blackRadius μ (a t) (v t) z))^2)) t:=by
  have bn:blackRadius μ (a t) (v t) z≠0:=div_ne_zero (blackScale_pos pos).ne' zn
  have D:HasDerivAt (fun t=>staticLapse μ (blackRadius μ (a t) (v t) z))
      (staticSlope μ (blackRadius μ (a t) (v t) z)*(v t*blackLapse μ (a t) (v t) w z/z)) t:=by
    have F:=static_lapse_jet μ (r:=blackRadius μ (a t) (v t) z) bn
    exact F.comp t (actual_blackRadius_time μ z ap pos da dv)
  unfold clockZ
  apply (dv.neg.fun_div (D.const_mul z) (mul_ne_zero zn fn)).congr_deriv
  simp only [Pi.neg_apply]
  field_simp [zn,fn]
  ring

theorem actual_clockT_z {μ a v w z:ℝ}(ap:a≠0)(zn:z≠0)(pos:0<scaleSq μ a v z)
    (rn:blackRadialJet μ a v z≠0)(fn:staticLapse μ (blackRadius μ a v z)≠0):
    HasDerivAt (clockT μ a v w)
      (-w/(z*staticLapse μ (blackRadius μ a v z))+
       v^2*blackLapse μ a v w z*staticSlope μ (blackRadius μ a v z)/
       (z^2*(staticLapse μ (blackRadius μ a v z))^2)) z:=by
  have bn:blackRadius μ a v z≠0:=div_ne_zero (blackScale_pos pos).ne' zn
  have DR:HasDerivAt (blackRadialJet μ a v)
      (staticSlope μ (blackRadius μ a v z)/(2*z^2)-blackRadialJet μ a v z/z) z:=by
    rw [←actual_radial_second ap zn pos rn]
    exact (differentiable_radialJet pos zn).hasDerivAt
  have DN:HasDerivAt (blackLapse μ a v w) (deriv (blackLapse μ a v w) z) z:=
    (actual_blackLapse_z pos).differentiableAt.hasDerivAt
  have DF:HasDerivAt (fun z=>staticLapse μ (blackRadius μ a v z))
      (staticSlope μ (blackRadius μ a v z)*blackRadialJet μ a v z) z:=
    (static_lapse_jet μ bn).comp z (actual_blackRadius_z pos zn)
  unfold clockT
  have T:=((DN.mul DR).neg.fun_div DF fn)
  have A:(fun z=> -blackLapse μ a v w z*blackRadialJet μ a v z/staticLapse μ (blackRadius μ a v z))=
      fun z=> (-(blackLapse μ a v w * blackRadialJet μ a v)) z/staticLapse μ (blackRadius μ a v z):=by
    funext z;simp [Pi.neg_apply,Pi.mul_apply]
  rw [A]
  apply T.congr_deriv
  simp only [Pi.neg_apply,Pi.mul_apply]
  have K:=actual_lapse_radial_relation (w:=w) ap zn pos
  have Q:=radial_square_identity ap zn pos
  have E:deriv (blackLapse μ a v w) z*blackRadialJet μ a v z+
      blackLapse μ a v w z*(staticSlope μ (blackRadius μ a v z)/(2*z^2)-blackRadialJet μ a v z/z)=
      blackLapse μ a v w z*staticSlope μ (blackRadius μ a v z)/z^2+w/z:=by
    linear_combination K
  rw [E]
  field_simp [fn,zn] at Q ⊢
  linear_combination (blackLapse μ a v w z*staticSlope μ (blackRadius μ a v z))*Q

theorem actual_closed_black_clock(μ z:ℝ){a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)(zn:z≠0)
    (pos:0<scaleSq μ (a t) (v t) z)
    (rn:blackRadialJet μ (a t) (v t) z≠0)
    (fn:staticLapse μ (blackRadius μ (a t) (v t) z)≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    deriv (clockT μ (a t) (v t) w) z=
      deriv (fun t=>clockZ μ (a t) (v t) z) t:=by
  rw [(actual_clockT_z ap zn pos rn fn).deriv,(actual_clockZ_time μ z ap zn pos fn da dv).deriv]

#print axioms actual_clockZ_time
#print axioms actual_clockT_z
#print axioms actual_closed_black_clock
end AdS5CFT4.Gauge.FLRW
