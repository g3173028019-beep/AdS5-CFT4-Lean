import AdS5CFT4.Gauge.FLRWPureMetric
/-! Actual extrinsic geometry and intrinsic proper-time jets of
the finite-z FLRW slices in the verified pure AdS FG chart.
Outward normal points toward decreasing z. Both the induced
spatial scale and lapse are differentiated as actual functions;
the physical intrinsic speed is d(LA/z)/dτ=v, not inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Filter
open scoped Topology

def d(a v w:ℝ):ℝ:=(2*a*w-v^2)/(4*a^2)

theorem lapse_formula(a v w z:ℝ):lapse a v w z=1-d a v w*z^2:=by
  unfold lapse d;ring

def cutScale(L a v z:ℝ):ℝ:=L*scale a v z/z
def cutLapse(L a v w z:ℝ):ℝ:=L*lapse a v w z/z

theorem lapse_z_jet(a v w z:ℝ):HasDerivAt (lapse a v w) (-2*d a v w*z) z:=by
  change HasDerivAt (fun q=>lapse a v w q) _ z
  simp_rw [lapse_formula]
  apply ((hasDerivAt_const z (1:ℝ)).fun_sub (((hasDerivAt_id' z).pow 2).const_mul (d a v w))).congr_deriv
  ring

theorem cutScale_z_jet(L a v z:ℝ)(zn:z≠0):
    HasDerivAt (cutScale L a v) (-L*scalePlus a v z/z^2) z:=by
  unfold cutScale
  apply (((scale_z_jet a v z).const_mul L).fun_div (hasDerivAt_id' z) zn).congr_deriv
  unfold scale scalePlus
  ring

theorem cutLapse_z_jet(L a v w z:ℝ)(zn:z≠0):
    HasDerivAt (cutLapse L a v w) (L*(-2*d a v w*z^2-lapse a v w z)/z^2) z:=by
  unfold cutLapse
  apply (((lapse_z_jet a v w z).const_mul L).fun_div (hasDerivAt_id' z) zn).congr_deriv
  ring

def mixedK(s:ℝ→ℝ)(L z:ℝ):ℝ:=(-z/L)*deriv (fun q=>(s q)^2) z/(2*(s z)^2)

theorem true_outward_normal(L z:ℝ)(ln:L≠0)(zn:z≠0):
    L^2/z^2*(-z/L)^2=1:=by field_simp [ln,zn]

theorem actual_mixedK {s:ℝ→ℝ}{p L z:ℝ}(ds:HasDerivAt s p z)(sn:s z≠0):
    mixedK s L z=(-z/L)*p/(s z):=by
  unfold mixedK
  have D:HasDerivAt (fun q=>(s q)^2) (2*s z*p) z:=by
    have J:=ds.pow 2
    change HasDerivAt (fun q:ℝ=>s q^2) _ z at J
    simpa using J
  rw [D.deriv]
  field_simp [sn]

theorem actual_Kspace {L a v z:ℝ}(ln:L≠0)(zn:z≠0)(an:scale a v z≠0):
    mixedK (cutScale L a v) L z=1/L+2*c a v*z^2/(L*scale a v z):=by
  have sn:cutScale L a v z≠0:=div_ne_zero (mul_ne_zero ln an) zn
  rw [actual_mixedK (cutScale_z_jet L a v z zn) sn]
  unfold cutScale
  field_simp [ln,zn,an]
  unfold scalePlus scale
  ring

theorem actual_Ktime {L a v w z:ℝ}(ln:L≠0)(zn:z≠0)(nn:lapse a v w z≠0):
    mixedK (cutLapse L a v w) L z=1/L+2*d a v w*z^2/(L*lapse a v w z):=by
  have sn:cutLapse L a v w z≠0:=div_ne_zero (mul_ne_zero ln nn) zn
  rw [actual_mixedK (cutLapse_z_jet L a v w z zn) sn]
  unfold cutLapse
  field_simp [ln,zn,nn]
  ring

theorem actual_cutScale_time {a v:ℝ→ℝ}{t w L z:ℝ}(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>cutScale L (a t) (v t) z)
      (L*v t*lapse (a t) (v t) w z/z) t:=by
  unfold cutScale
  apply (((scale_time_jet (z:=z) ap da dv).const_mul L).div_const z).congr_deriv
  ring

def properSpeed(L z:ℝ)(a v w:ℝ→ℝ)(t:ℝ):ℝ:=
  deriv (fun y=>cutScale L (a y) (v y) z) t/cutLapse L (a t) (v t) (w t) z

theorem proper_speed_actual {L z:ℝ}(ln:L≠0)(zn:z≠0){a v w:ℝ→ℝ}{t:ℝ}(ap:a t≠0)
    (nn:lapse (a t) (v t) (w t) z≠0)(da:HasDerivAt a (v t) t)(dv:HasDerivAt v (w t) t):
    properSpeed L z a v w t=v t:=by
  unfold properSpeed cutLapse
  rw [(actual_cutScale_time ap da dv).deriv]
  field_simp [ln,zn,nn]

def properAcceleration(L z:ℝ)(a v w:ℝ→ℝ)(t:ℝ):ℝ:=
  deriv (properSpeed L z a v w) t/cutLapse L (a t) (v t) (w t) z

theorem proper_acceleration_actual {L z:ℝ}(ln:L≠0)(zn:z≠0){a v w:ℝ→ℝ}{t:ℝ}
    (ap:∀ᶠ y in 𝓝 t,a y≠0)(nn:∀ᶠ y in 𝓝 t,lapse (a y) (v y) (w y) z≠0)
    (da:∀ᶠ y in 𝓝 t,HasDerivAt a (v y) y)(dv:∀ᶠ y in 𝓝 t,HasDerivAt v (w y) y)
    (dvt:HasDerivAt v (w t) t):
    properAcceleration L z a v w t=w t/cutLapse L (a t) (v t) (w t) z:=by
  have E:properSpeed L z a v w=ᶠ[𝓝 t] v:=by
    filter_upwards [ap,nn,da,dv] with y ay ny dy vy
    exact proper_speed_actual ln zn ay ny dy vy
  unfold properAcceleration
  rw [E.deriv_eq,dvt.deriv]

#print axioms actual_Kspace
#print axioms actual_Ktime
#print axioms proper_speed_actual
#print axioms proper_acceleration_actual
end AdS5CFT4.Gauge.FLRW
