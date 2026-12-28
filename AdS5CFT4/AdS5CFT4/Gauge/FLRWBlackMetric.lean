import AdS5CFT4.Gauge.FLRWBlackChart
/-! The true static black-brane metric pulled back by the measured
FLRW radius and the candidate static-time differential. Cross and
diagonal rows are exact; existence of an integrated time coordinate
is a separate closed-one-form problem (pure μ=0 was explicit).
No apparent/event horizon or global extension is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

def clockZ(μ a v z:ℝ):ℝ:= -v/(z*staticLapse μ (blackRadius μ a v z))
def clockT(μ a v w z:ℝ):ℝ:=
  -blackLapse μ a v w z*blackRadialJet μ a v z/staticLapse μ (blackRadius μ a v z)

theorem exact_black_metric_form {μ a v w z dt dz dx2:ℝ}(ap:a≠0)(zn:z≠0)
    (pos:0<scaleSq μ a v z)(fn:staticLapse μ (blackRadius μ a v z)≠0):
    -staticLapse μ (blackRadius μ a v z)*(clockT μ a v w z*dt+clockZ μ a v z*dz)^2+
      (v*blackLapse μ a v w z/z*dt+blackRadialJet μ a v z*dz)^2/
        staticLapse μ (blackRadius μ a v z)+(blackRadius μ a v z)^2*dx2=
      (dz^2-(blackLapse μ a v w z)^2*dt^2+(blackScale μ a v z)^2*dx2)/z^2:=by
  have Q:=radial_square_identity ap zn pos
  unfold clockT clockZ
  field_simp [zn,fn] 
  have A:(blackRadius μ a v z)^2*z^2=(blackScale μ a v z)^2:=by
    unfold blackRadius
    field_simp [zn]
  rw [←A]
  have Q':(blackRadialJet μ a v z)^2*z^2=
      staticLapse μ (blackRadius μ a v z)+v^2:=by rw [Q];field_simp [zn]
  linear_combination ((-(blackLapse μ a v w z)^2*dt^2+dz^2))*Q'

theorem true_black_metric_pullback {μ z t w dt dz dx2:ℝ}{a v:ℝ→ℝ}{T:ℝ→ℝ→ℝ}
    (ap:a t≠0)(zn:z≠0)(pos:0<scaleSq μ (a t) (v t) z)
    (fn:staticLapse μ (blackRadius μ (a t) (v t) z)≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t)
    (dT:HasDerivAt (fun t=>T t z) (clockT μ (a t) (v t) w z) t)
    (dZ:HasDerivAt (T t) (clockZ μ (a t) (v t) z) z):
    -staticLapse μ (blackRadius μ (a t) (v t) z)*
       (deriv (fun y=>T y z) t*dt+deriv (T t) z*dz)^2+
      (deriv (fun y=>blackRadius μ (a y) (v y) z) t*dt+
        deriv (blackRadius μ (a t) (v t)) z*dz)^2/
        staticLapse μ (blackRadius μ (a t) (v t) z)+
      (blackRadius μ (a t) (v t) z)^2*dx2=
      (dz^2-(blackLapse μ (a t) (v t) w z)^2*dt^2+(blackScale μ (a t) (v t) z)^2*dx2)/z^2:=by
  rw [dT.deriv,dZ.deriv,(actual_blackRadius_z pos zn).deriv,
    (actual_blackRadius_time μ z ap pos da dv).deriv]
  exact exact_black_metric_form ap zn pos fn

#print axioms exact_black_metric_form
#print axioms true_black_metric_pullback
end AdS5CFT4.Gauge.FLRW
