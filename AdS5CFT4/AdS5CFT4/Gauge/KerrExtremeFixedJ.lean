import AdS5CFT4.Gauge.KerrExtremeGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! A real, explicit fixed-angular-momentum family through any
positive extremal equal-spin horizon u0. Set h=1+nonext. Instead
of assuming a fixed-charge differential, solve the exact quadratic
for h(u) and retain the physical positive-root branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrExtreme
open AdS5CFT4.Moduli.EqualSpin
open Real Filter Set
open scoped Topology
def jSq(u:ℝ):ℝ:=2*u^3*(1+u)^2*(2*u+1)
def B(u:ℝ):ℝ:=2*u^3*(1+u)^2
def chargeC(u:ℝ):ℝ:=4*u^3*(1+u)^3
def disc(u0 u:ℝ):ℝ:=B u^2+4*jSq u0*chargeC u
def hAt(u0 u:ℝ):ℝ:=(sqrt (disc u0 u)-B u)/(2*jSq u0)
def wAt(u0 u:ℝ):ℝ:=sqrt ((2*(1+u)-hAt u0 u)/(2*u))
lemma jSq_pos {u:ℝ}(hu:0<u):0<jSq u:=by unfold jSq;positivity
lemma B_pos {u:ℝ}(hu:0<u):0<B u:=by unfold B;positivity
lemma C_pos {u:ℝ}(hu:0<u):0<chargeC u:=by unfold chargeC;positivity
lemma disc_pos {u0 u:ℝ}(h0:0<u0)(hu:0<u):0<disc u0 u:=by
  unfold disc
  positivity [jSq_pos h0,C_pos hu]
theorem h_positive {u0 u:ℝ}(h0:0<u0)(hu:0<u):0<hAt u0 u:=by
  unfold hAt
  apply div_pos _ (by positivity [jSq_pos h0])
  apply sub_pos.mpr
  have R:B u<sqrt (disc u0 u):=by
    apply (Real.lt_sqrt (B_pos hu).le).2
    unfold disc
    exact lt_add_of_pos_right _ (by positivity [jSq_pos h0,C_pos hu])
  exact R
theorem h_eq {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    jSq u0*hAt u0 u^2+B u*hAt u0 u=chargeC u:=by
  have S:(sqrt (disc u0 u))^2=disc u0 u:=sq_sqrt (disc_pos h0 hu).le
  unfold hAt
  field_simp [(jSq_pos h0).ne']
  unfold disc at S ⊢
  linear_combination S
theorem h_at_extreme {u0:ℝ}(h0:0<u0):hAt u0 u0=1:=by
  have E:chargeC u0=jSq u0+B u0:=by unfold chargeC jSq B;ring
  have D:disc u0 u0=(B u0+2*jSq u0)^2:=by unfold disc;rw [E];ring
  unfold hAt
  rw [D,sqrt_sq (by positivity [B_pos h0,jSq_pos h0])]
  field_simp [(jSq_pos h0).ne'] <;>ring
theorem rotation_positive {u0 u:ℝ}(h0:0<u0)(hu:0<u):0<2*(1+u)-hAt u0 u:=by
  have E:=h_eq h0 hu
  have R:0<jSq u0*hAt u0 u^2:=by positivity [jSq_pos h0,h_positive h0 hu]
  have Q:B u*(2*(1+u)-hAt u0 u)=jSq u0*hAt u0 u^2:=by
    have K:chargeC u=B u*(2*(1+u)):=by unfold chargeC B;ring
    rw [K] at E
    linear_combination -E
  exact (mul_pos_iff_of_pos_left (B_pos hu)).1 (Q.symm ▸ R)
theorem w_sq {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    wAt u0 u^2=(2*(1+u)-hAt u0 u)/(2*u):=by
  unfold wAt
  exact sq_sqrt (div_nonneg (rotation_positive h0 hu).le (by positivity))
theorem actual_nonext {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    nonext u (wAt u0 u)=hAt u0 u-1:=by
  unfold nonext
  rw [w_sq h0 hu]
  field_simp [hu.ne'] <;>ring
theorem actual_cap {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    cap u (wAt u0 u)=hAt u0 u/2:=by
  unfold cap
  rw [w_sq h0 hu]
  field_simp [hu.ne'] <;>ring
theorem fixed_J_sq {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    (mass u (wAt u0 u)*spin u (wAt u0 u))^2=jSq u0:=by
  have E:=h_eq h0 hu
  have M:=actual_cap h0 hu
  unfold mass spin
  rw [M]
  simp only [mul_pow,div_pow]
  rw [w_sq h0 hu]
  field_simp [(h_positive h0 hu).ne',hu.ne',show 1+u≠0 by positivity]
  unfold B chargeC at E
  linear_combination -E
theorem fixed_J {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    mass u (wAt u0 u)*spin u (wAt u0 u)=sqrt (jSq u0):=by
  rw [←fixed_J_sq h0 hu,sqrt_sq_eq_abs]
  apply (abs_of_nonneg _).symm
  have P:0<cap u (wAt u0 u):=by rw [actual_cap h0 hu];positivity [h_positive h0 hu]
  have W:0≤wAt u0 u:=sqrt_nonneg _
  exact mul_nonneg (div_nonneg (by positivity) P.le) (div_nonneg (mul_nonneg hu.le W) (by positivity))
#print axioms fixed_J
#print axioms h_at_extreme
end AdS5CFT4.Gauge.KerrExtreme
