import AdS5CFT4.Moduli.EqualSpinKerrLapse
/-! True extremal equal-angular Kerr-AdS5 lapse and corotating
near-horizon scaling in the original dimensionless x=r²/L².
Original metric of 1105.4167 (2.18–21), not imposed AdS2 throat.
We keep angular velocity w=LΩ_H, including its extremal >1 value. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrExtreme
open AdS5CFT4.Moduli.EqualSpin
open Real
theorem extreme_relation {u w:ℝ}(hu:0<u)(h:nonext u w=0):
    2*u*(w^2-1)=1:=by unfold nonext at h;linarith
theorem extreme_cap {u w:ℝ}(h:nonext u w=0):cap u w=1/2:=by unfold nonext at h;unfold cap;linarith
theorem extreme_mass {u w:ℝ}(h:nonext u w=0):
    mass u w=2*u*(1+u)^2:=by unfold mass;rw [extreme_cap h];ring
theorem extreme_fiber {u w:ℝ}(hu:0<u)(h:nonext u w=0):
    fiberC u w=u^2*(2*u+1):=by
  rw [fiber_exact hu,extreme_cap h]
  linear_combination u^2*extreme_relation hu h
theorem extreme_lapse {u w x:ℝ}(hu:0<u)(h:nonext u w=0)(hx:x≠0):
    lapse u w x=(x-u)^2*(x+2*u+1)/x^2:=by
  unfold lapse
  rw [extreme_mass h,extreme_fiber hu h]
  unfold spin
  field_simp [hx,show 1+u≠0 by positivity]
  linear_combination x*u^2*extreme_relation hu h
theorem extreme_drag_num {u w:ℝ}(hu:0<u)(h:nonext u w=0):
    mass u w*spin u w=2*w*u^2*(1+u):=by
  rw [extreme_mass h]
  unfold spin
  field_simp [show 1+u≠0 by positivity] <;>ring
theorem extreme_horizon_sq {u w:ℝ}(hu:0<u)(h:nonext u w=0):
    squashing u w u=2*(u+1):=by
  unfold squashing
  rw [extreme_fiber hu h]
  field_simp [hu.ne'] <;>ring
def scaledX(u e R:ℝ):ℝ:=u+e*R
def lapseRate(u w e R:ℝ):ℝ:=R^2*(scaledX u e R+2*u+1)/(scaledX u e R)^2
def dragRate(u w e R:ℝ):ℝ:=
  w*R*(scaledX u e R+u)/((scaledX u e R)^2+fiberC u w)
theorem lapse_pull {u w e R:ℝ}(hu:0<u)(h:nonext u w=0)(hx:scaledX u e R≠0)(he:e≠0):
    lapse u w (scaledX u e R)/e^2=lapseRate u w e R:=by
  rw [extreme_lapse hu h hx]
  unfold lapseRate scaledX
  field_simp [hx,he]
  <;>ring
theorem drag_pull {u w e R:ℝ}(hu:0<u)(h:nonext u w=0)(he:e≠0)
    (D:(scaledX u e R)^2+fiberC u w≠0):
    (w-dragging u w (scaledX u e R))/e=dragRate u w e R:=by
  unfold dragging dragRate
  rw [extreme_drag_num hu h,extreme_fiber hu h]
  have D':(scaledX u e R)^2+u^2*(2*u+1)≠0:=by simpa [extreme_fiber hu h] using D
  unfold scaledX at *
  field_simp [D',he] <;>ring
theorem lapseRate_zero {u w R:ℝ}:
    lapseRate u w 0 R= R^2*(3*u+1)/u^2:=by unfold lapseRate scaledX;ring_nf
theorem dragRate_zero {u w R:ℝ}(hu:0<u)(h:nonext u w=0):
    dragRate u w 0 R=w*R/(u*(u+1)):=by
  unfold dragRate scaledX
  rw [extreme_fiber hu h]
  norm_num
  field_simp [hu.ne',show u+1≠0 by positivity] <;>ring
#print axioms extreme_lapse
#print axioms lapse_pull
#print axioms drag_pull
end AdS5CFT4.Gauge.KerrExtreme
