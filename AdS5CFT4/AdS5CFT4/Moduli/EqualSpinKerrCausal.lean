import AdS5CFT4.Moduli.EqualSpinKerrLapse
import AdS5CFT4.Moduli.GlobalKGAngularGeometry
/-! Actual stationary metric evaluated in the round S3 quaternion
tangent frame; fiber direction is the simultaneous rotation of both
complex coordinate planes. The radial chart x=r²/L² has g_xx=L²/(4xf).
The horizon-generator squared norm factorizes throughout the exterior.
This gives a strict causal Hawking–Reall threshold, not an assertion
that a particular dynamical superradiant mode has been constructed. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open GlobalKG.Angular Real Finset
open scoped BigOperators

def frameMetric(L u w x:ℝ)(V W:Fin 5→ℝ):ℝ:=
  -lapse u w x/squashing u w x*V 0*W 0+
    L^2/(4*x*lapse u w x)*V 1*W 1+
    L^2*x*squashing u w x*(V 2-dragging u w x/L*V 0)*(W 2-dragging u w x/L*W 0)+
    L^2*x*(V 3*W 3+V 4*W 4)
def components(q:V)(t r:ℝ)(j:V):Fin 5→ℝ:=
  ![t,r,dot (qFrame q 0) j,dot (qFrame q 1) j,dot (qFrame q 2) j]
def metric(L u w x:ℝ)(q:V)(t r:ℝ)(j:V)(t' r':ℝ)(j':V):ℝ:=
  frameMetric L u w x (components q t r j) (components q t' r' j')
def horizonGenerator(L w:ℝ)(q:V):V:=(w/L) • qFrame q 0

theorem true_fiber_tangent(L w:ℝ)(q:V):dot q (horizonGenerator L w q)=0:=by
  unfold horizonGenerator dot
  simp only [Pi.smul_apply,smul_eq_mul]
  have h:dot q (qFrame q 0)=0:=frame_tangent q 0
  unfold dot at h
  have e:∑i:Axis,q i*(w/L*qFrame q 0 i)=(w/L)*(∑i:Axis,q i*qFrame q 0 i):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [e,h,mul_zero]

lemma generator_components(L w:ℝ)(q:V)(hq:dot q q=1):
    components q 1 0 (horizonGenerator L w q)=![1,0,w/L,0,0]:=by
  have h(i:Fin 3):dot (qFrame q i) (horizonGenerator L w q)=(if i=0 then w/L else 0):=by
    unfold dot horizonGenerator
    simp only [Pi.smul_apply,smul_eq_mul]
    have e:(∑j:Axis,qFrame q i j*(w/L*qFrame q 0 j))=(w/L)*dot (qFrame q i) (qFrame q 0):=by
      unfold dot
      rw [mul_sum];apply sum_congr rfl;intro j _;ring
    rw [e,frame_ortho q hq i 0];split_ifs <;>ring
  unfold components
  simp [h]

def generatorNorm(u w x:ℝ):ℝ:=
  -lapse u w x/squashing u w x+x*squashing u w x*(w-dragging u w x)^2

theorem actual_generator_norm_read {L:ℝ}(lp:0<L)(u w x:ℝ)(q:V)(hq:dot q q=1):
    metric L u w x q 1 0 (horizonGenerator L w q) 1 0 (horizonGenerator L w q)=generatorNorm u w x:=by
  unfold metric
  rw [generator_components L w q hq]
  unfold frameMetric generatorNorm
  norm_num
  field_simp [lp.ne']
  <;>ring

theorem generator_norm_factor {u w x:ℝ}(up:0<u)(d:0<nonext u w)(xp:0<x):
    generatorNorm u w x= -(x-u)*(1+(1-w^2)*(x+u))/x:=by
  have dn:0<x^2+fiberC u w:=add_pos_of_pos_of_nonneg (by positivity) (fiber_nonneg up d)
  have sq:squashing u w x=(x^2+fiberC u w)/x^2:=by
    unfold squashing;field_simp [xp.ne'] <;>ring
  have num: -(x-u)*quadratic u w x*x+w^2*(x^2-u^2)^2=
      -(x-u)*(1+(1-w^2)*(x+u))*(x^2+fiberC u w):=by
    unfold quadratic
    rw [fiber_exact up]
    field_simp [cap_nonzero d,up.ne']
    unfold cap
    ring
  calc
    generatorNorm u w x=(-(x-u)*quadratic u w x*x+w^2*(x^2-u^2)^2)/
      (x*(x^2+fiberC u w)):=by
        unfold generatorNorm dragging
        rw [sq,lapse_factor up d xp.ne',dragging_num up d]
        field_simp [xp.ne',dn.ne']
        <;>ring
    _=_:=by
      rw [num]
      field_simp [xp.ne',dn.ne']

theorem physical_K_norm {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)(q:V)(hq:dot q q=1):
    metric L u w x q 1 0 (horizonGenerator L w q) 1 0 (horizonGenerator L w q)=
      -(x-u)*(1+(1-w^2)*(x+u))/x:=by
  rw [actual_generator_norm_read lp u w x q hq,generator_norm_factor up d (lt_trans up hx)]

theorem globally_timelike {u w:ℝ}(up:0<u)(d:0<nonext u w)(hw:w^2≤1){x:ℝ}(hx:u<x):
    generatorNorm u w x<0:=by
  have xp:=lt_trans up hx
  rw [generator_norm_factor up d xp]
  have b:0<1+(1-w^2)*(x+u):=by
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hw) (by positivity))
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) b) xp

def lightCylinder(u w:ℝ):ℝ:=1/(w^2-1)-u
theorem outer_light_cylinder {u w:ℝ}(up:0<u)(d:0<nonext u w)(hw:1<w^2):
    u<lightCylinder u w:=by
  unfold lightCylinder
  have e:0<w^2-1:=sub_pos.mpr hw
  have a:(2*u)*(w^2-1)<1:=by unfold nonext at d;nlinarith
  have h:2*u<1/(w^2-1):=(lt_div_iff₀ e).2 a
  linarith
theorem cylinder_is_null {u w:ℝ}(up:0<u)(d:0<nonext u w)(hw:1<w^2):
    generatorNorm u w (lightCylinder u w)=0:=by
  have xp:=lt_trans up (outer_light_cylinder up d hw)
  rw [generator_norm_factor up d xp]
  unfold lightCylinder
  field_simp [(sub_pos.mpr hw).ne']
  ring
theorem beyond_cylinder_spacelike {u w x:ℝ}(up:0<u)(d:0<nonext u w)(hw:1<w^2)(hx:lightCylinder u w<x):
    0<generatorNorm u w x:=by
  have h:=outer_light_cylinder up d hw
  have ux:=lt_trans h hx
  have xp:=lt_trans up ux
  rw [generator_norm_factor up d xp]
  unfold lightCylinder at hx
  have c:0<w^2-1:=sub_pos.mpr hw
  have e:1/(w^2-1)<x+u:=by linarith
  have b:= (div_lt_iff₀ c).mp e
  have z:1+(1-w^2)*(x+u)<0:=by nlinarith
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) z) xp

theorem hawking_reall_sharp {u w:ℝ}(up:0<u)(d:0<nonext u w):
    (∀x>u,generatorNorm u w x<0)↔w^2≤1:=by
  constructor
  · intro h
    by_contra H
    have hw:1<w^2:=lt_of_not_ge H
    have z:=h (lightCylinder u w) (outer_light_cylinder up d hw)
    rw [cylinder_is_null up d hw] at z
    exact lt_irrefl _ z
  · intro hw x hx;exact globally_timelike up d hw hx

#print axioms true_fiber_tangent
#print axioms physical_K_norm
#print axioms hawking_reall_sharp
#print axioms beyond_cylinder_spacelike
end AdS5CFT4.Moduli.EqualSpin
