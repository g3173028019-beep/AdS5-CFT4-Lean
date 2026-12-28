import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! True Minkowski proper times and acceleration of both endpoints.
The same formula includes a finite radial cutoff zm<b by setting
the endpoint hyperbola radius c=√(b²−zm²), not b itself. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real
def endpointT(c s:ℝ):ℝ:=c*sinh (s/c)
def endpointX(c ε s:ℝ):ℝ:=ε*c*cosh (s/c)
def velocityT(c s:ℝ):ℝ:=cosh (s/c)
def velocityX(c ε s:ℝ):ℝ:=ε*sinh (s/c)
def accelerationT(c s:ℝ):ℝ:=sinh (s/c)/c
def accelerationX(c ε s:ℝ):ℝ:=ε*cosh (s/c)/c
lemma proper_tilt(c s:ℝ):HasDerivAt (fun x=>x/c) (1/c) s:=(hasDerivAt_id s).div_const c
theorem endpoint_t_jet{c:ℝ}(hc:0<c)(s:ℝ):
 HasDerivAt (endpointT c) (velocityT c s) s:=by
 apply (((Real.hasDerivAt_sinh (s/c)).comp s (proper_tilt c s)).const_mul c).congr_deriv
 unfold velocityT
 field_simp [hc.ne']
theorem endpoint_x_jet{c:ℝ}(hc:0<c)(ε s:ℝ):
 HasDerivAt (endpointX c ε) (velocityX c ε s) s:=by
 apply (((Real.hasDerivAt_cosh (s/c)).comp s (proper_tilt c s)).const_mul (ε*c)).congr_deriv
 unfold velocityX
 field_simp [hc.ne']
theorem velocity_t_jet(c s:ℝ):HasDerivAt (velocityT c) (accelerationT c s) s:=by
 apply ((Real.hasDerivAt_cosh (s/c)).comp s (proper_tilt c s)).congr_deriv
 unfold accelerationT
 ring
theorem velocity_x_jet(c ε s:ℝ):HasDerivAt (velocityX c ε) (accelerationX c ε s) s:=by
 apply (((Real.hasDerivAt_sinh (s/c)).comp s (proper_tilt c s)).const_mul ε).congr_deriv
 unfold accelerationX
 ring
theorem actual_proper_speed(c ε s:ℝ)(e:ε^2=1):
 -(velocityT c s)^2+(velocityX c ε s)^2= -1:=by
 unfold velocityT velocityX
 rw [mul_pow,e,one_mul]
 linarith [Real.cosh_sq_sub_sinh_sq (s/c)]
theorem actual_proper_accel{c:ℝ}(hc:0<c)(ε s:ℝ)(e:ε^2=1):
 -(accelerationT c s)^2+(accelerationX c ε s)^2=1/c^2:=by
 unfold accelerationT accelerationX
 rw [div_pow,div_pow,mul_pow,e,one_mul]
 field_simp [hc.ne']
 linarith [Real.cosh_sq_sub_sinh_sq (s/c)]
theorem endpoint_hyperbola(c ε s:ℝ)(e:ε^2=1):
 (endpointX c ε s)^2-(endpointT c s)^2=c^2:=by
 unfold endpointX endpointT
 rw [mul_pow,mul_pow,mul_pow,e,one_mul]
 linear_combination c^2*Real.cosh_sq_sub_sinh_sq (s/c)
def cutoffRadius(b zm:ℝ):ℝ:=sqrt (b^2-zm^2)
theorem cutoff_positive{b zm:ℝ}(zm0:0≤zm)(h:zm<b):0<cutoffRadius b zm:=by
 unfold cutoffRadius
 exact sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr h) (by linarith:0<b+zm)])
theorem cutoff_accel{b zm:ℝ}(zm0:0≤zm)(h:zm<b)(ε s:ℝ)(e:ε^2=1):
 -(accelerationT (cutoffRadius b zm) s)^2+(accelerationX (cutoffRadius b zm) ε s)^2=
 1/(b^2-zm^2):=by
 rw [actual_proper_accel (cutoff_positive zm0 h) ε s e]
 unfold cutoffRadius
 rw [Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr h) (by linarith:0<b+zm)])]
theorem always_spacelike_pair{c:ℝ}(hc:0<c)(t0 t1:ℝ):
 |t1-t0|<sqrt (t1^2+c^2)+sqrt (t0^2+c^2):=by
 have E(t:ℝ):|t|<sqrt (t^2+c^2):=by
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hc])
 exact (abs_sub t1 t0).trans_lt (add_lt_add (E t1) (E t0))
#print axioms actual_proper_speed
#print axioms cutoff_accel
#print axioms always_spacelike_pair
end AdS5CFT4.Moduli.AcceleratedPair
