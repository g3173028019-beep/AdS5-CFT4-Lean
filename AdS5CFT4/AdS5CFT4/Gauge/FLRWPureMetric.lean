import AdS5CFT4.Gauge.FLRWPureChart
/-! The actual Poincare metric pullback determined by the four
measured Jacobian entries. This is an equality of quadratic forms
for arbitrary real tangent vectors, hence all 25 metric cells.
The local time/radial Jacobian is nonsingular for A>0,N≠0;
no claim of a globally injective FLRW chart at its caustics. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

theorem scale_square_difference(a v z:ℝ)(an:a≠0):
    scalePlus a v z^2-v^2*z^2=scale a v z^2:=by
  unfold scalePlus scale c
  field_simp [an] <;>ring

theorem exact_tangent_pullback(a v w z L dt dz dx2:ℝ)
    (an:a≠0)(zn:z≠0)(s:scale a v z≠0):
    L^2/(radial a v z)^2*
     ((-z*v*lapse a v w z/(scale a v z)^2*dt+
       scalePlus a v z/(scale a v z)^2*dz)^2-
      (scalePlus a v z*lapse a v w z/(scale a v z)^2*dt-
       v*z/(scale a v z)^2*dz)^2+dx2)=
      L^2/z^2*(dz^2-lapse a v w z^2*dt^2+scale a v z^2*dx2):=by
  have Q:=scale_square_difference a v z an
  unfold radial
  field_simp [zn,s]
  linear_combination -(L^2)*((lapse a v w z)^2*dt^2-dz^2)*Q

def truePoincarePullback(a v η:ℝ→ℝ)(t z L dt dz dx2:ℝ):ℝ:=
  L^2/(radial (a t) (v t) z)^2*
    ((deriv (fun y=>radial (a y) (v y) z) t*dt+
       deriv (radial (a t) (v t)) z*dz)^2-
     (deriv (fun y=>clockCoord (a y) (v y) (η y) z) t*dt+
       deriv (clockCoord (a t) (v t) (η t)) z*dz)^2+dx2)

theorem actual_FLRW_FG_metric {a v η:ℝ→ℝ}{t w z L dt dz dx2:ℝ}
    (an:a t≠0)(zn:z≠0)(s:scale (a t) (v t) z≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t)(dη:HasDerivAt η (1/a t) t):
    truePoincarePullback a v η t z L dt dz dx2=
      L^2/z^2*(dz^2-lapse (a t) (v t) w z^2*dt^2+scale (a t) (v t) z^2*dx2):=by
  unfold truePoincarePullback
  rw [(radial_time_jet an s da dv).deriv,(radial_z_jet s).deriv,
    (clock_time_jet an s da dv dη).deriv,(clock_z_jet an s).deriv]
  convert exact_tangent_pullback (a t) (v t) w z L dt dz dx2 an zn s using 1 <;>ring

theorem actual_chart_jacobian {a v η:ℝ→ℝ}{t w z:ℝ}
    (an:a t≠0)(s:scale (a t) (v t) z≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t)(dη:HasDerivAt η (1/a t) t):
    deriv (fun y=>clockCoord (a y) (v y) (η y) z) t*deriv (radial (a t) (v t)) z-
      deriv (clockCoord (a t) (v t) (η t)) z*deriv (fun y=>radial (a y) (v y) z) t=
      lapse (a t) (v t) w z/(scale (a t) (v t) z)^2:=by
  rw [(radial_time_jet an s da dv).deriv,(radial_z_jet s).deriv,
    (clock_time_jet an s da dv dη).deriv,(clock_z_jet an s).deriv]
  field_simp [s]
  have Q:=scale_square_difference (a t) (v t) z an
  linear_combination (lapse (a t) (v t) w z)*Q

#print axioms actual_FLRW_FG_metric
#print axioms actual_chart_jacobian
end AdS5CFT4.Gauge.FLRW
