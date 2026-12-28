import AdS5CFT4.Gauge.FLRWConformalMode
/-! True conformal-time pullback of a scalar mode, of four-dimensional
Weyl weight one. Both proper-time derivatives are measured. The
curvature coupling cancels all scale-factor-dependent terms in the
rescaled wave exactly, without a slow-expansion approximation. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW

def conformalMode(a η f:ℝ→ℝ)(t:ℝ):ℝ:=f (η t)/a t
def conformalVelocity(a v η f g:ℝ→ℝ)(t:ℝ):ℝ:=(g (η t)-v t*f (η t))/(a t)^2

theorem actual_conformal_velocity {a v η f g:ℝ→ℝ}{t:ℝ}
    (an:a t≠0)(da:HasDerivAt a (v t) t)(dη:HasDerivAt η (1/a t) t)
    (df:HasDerivAt f (g (η t)) (η t)):
    HasDerivAt (conformalMode a η f) (conformalVelocity a v η f g t) t:=by
  have D:HasDerivAt (fun y=>f (η y)) (g (η t)*(1/a t)) t:=df.comp t dη
  unfold conformalMode conformalVelocity
  apply (D.fun_div da an).congr_deriv
  field_simp [an]

def conformalAcceleration(a v w F G B:ℝ):ℝ:=(B-3*v*G+(2*v^2-a*w)*F)/a^3

theorem actual_conformal_acceleration {a v η f g:ℝ→ℝ}{t w b:ℝ}
    (an:a t≠0)(da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t)
    (dη:HasDerivAt η (1/a t) t)(df:HasDerivAt f (g (η t)) (η t))
    (dg:HasDerivAt g b (η t)):
    HasDerivAt (conformalVelocity a v η f g)
      (conformalAcceleration (a t) (v t) w (f (η t)) (g (η t)) b) t:=by
  have F:=df.comp t dη
  have G:=dg.comp t dη
  have N:=G.fun_sub (dv.fun_mul F)
  unfold conformalVelocity conformalAcceleration
  apply (N.fun_div (da.pow 2) (pow_ne_zero _ an)).congr_deriv
  simp only [Function.comp_apply,Pi.pow_apply]
  field_simp [an]
  ring

theorem actual_conformal_cancellation(a v w F G B k:ℝ)(an:a≠0):
    curvatureOscillator a v w (F/a) ((G-v*F)/a^2)
      (conformalAcceleration a v w F G B) k=(B+k^2*F)/a^3:=by
  unfold curvatureOscillator conformalAcceleration
  field_simp [an]
  ring

theorem actual_FLRW_mode_flat_wave {a v η f g:ℝ→ℝ}
    (an:∀t,a t≠0)(da:∀t,HasDerivAt a (v t) t)(dη:∀t,HasDerivAt η (1/a t) t)
    (df:∀s,HasDerivAt f (g s) s){x:X4}{w b:ℝ}
    (dv:HasDerivAt v w (x 0))(dg:HasDerivAt g b (η (x 0)))(k:ℝ):
    originalConformalWave a (realMode (conformalMode a η f) k) x=
      -(b+k^2*f (η (x 0)))/a (x 0)^3*Real.cos (k*x 1):=by
  have DQ(t:ℝ):HasDerivAt (conformalMode a η f) (conformalVelocity a v η f g t) t:=
    actual_conformal_velocity (an t) (da t) (dη t) (df _)
  have DU:=actual_conformal_acceleration (an (x 0)) (da (x 0)) dv (dη (x 0)) (df _) dg
  rw [true_separated_mode (a:=a) (v:=v) an da DQ dv DU k]
  unfold conformalMode conformalVelocity
  rw [actual_conformal_cancellation _ _ _ _ _ _ _ (an (x 0))]
  ring

#print axioms actual_conformal_velocity
#print axioms actual_conformal_acceleration
#print axioms actual_FLRW_mode_flat_wave
end AdS5CFT4.Gauge.FLRW
