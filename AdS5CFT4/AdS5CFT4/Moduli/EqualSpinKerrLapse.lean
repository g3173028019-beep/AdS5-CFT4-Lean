import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
/-! Neutral five-dimensional equal angular momenta Myers–Perry–AdS,
cohomogeneity-one coordinates. Source for the classical metric is
Dias, Horowitz, Santos, arXiv:1105.4167, equations (2.18)–(2.21).
Use x=r²/L², u=r_+²/L², w=L Ω_H, b=a/L, m=r_M²/L². The
original lapse, squashing and angular shift are independently
factorized; no causal bound or thermodynamic transition inserted
as a premise. The complete rotating Einstein PDE is not derived
in this algebraic leaf. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open Real

def cap(u w:ℝ):ℝ:=1+u*(1-w^2)
def nonext(u w:ℝ):ℝ:=1+2*u*(1-w^2)
def spin(u w:ℝ):ℝ:=u*w/(1+u)
def mass(u w:ℝ):ℝ:=u*(1+u)^2/cap u w
def fiberC(u w:ℝ):ℝ:=mass u w*(spin u w)^2
def lapse(u w x:ℝ):ℝ:=
  1+x-mass u w*(1-(spin u w)^2)/x+fiberC u w/x^2
def squashing(u w x:ℝ):ℝ:=1+fiberC u w/x^2
def dragging(u w x:ℝ):ℝ:=mass u w*spin u w/(x^2+fiberC u w)
def quadratic(u w x:ℝ):ℝ:=x^2+(u+1)*x-fiberC u w/u

lemma cap_positive {u w:ℝ}(d:0<nonext u w):0<cap u w:=by unfold nonext at d;unfold cap;linarith
lemma cap_nonzero {u w:ℝ}(d:0<nonext u w):cap u w≠0:=(cap_positive d).ne'
lemma mass_positive {u w:ℝ}(up:0<u)(d:0<nonext u w):0<mass u w:=by
  unfold mass
  exact div_pos (by positivity) (cap_positive d)
lemma fiber_nonneg {u w:ℝ}(up:0<u)(d:0<nonext u w):0≤fiberC u w:=by
  unfold fiberC;exact mul_nonneg (mass_positive up d).le (sq_nonneg _)
lemma squashing_positive {u w x:ℝ}(up:0<u)(d:0<nonext u w):0<squashing u w x:=by
  unfold squashing
  have e:=fiber_nonneg up d
  positivity
theorem spin_subAdS {u w:ℝ}(up:0<u)(d:0<nonext u w):(spin u w)^2<1:=by
  unfold spin
  rw [div_pow]
  apply (div_lt_iff₀ (by positivity : 0<(1+u)^2)).2
  have h:=mul_pos up d
  unfold nonext at d h
  nlinarith

theorem fiber_exact {u w:ℝ}(up:0<u):
    fiberC u w=u^3*w^2/cap u w:=by
  unfold fiberC mass spin
  by_cases h:cap u w=0
  · rw [h];simp
  · field_simp [h,show 1+u≠0 by positivity] <;>ring

theorem horizon_mass_identity {u w:ℝ}(up:0<u)(d:0<nonext u w):
    mass u w*(1-(spin u w)^2)=u^2+u+fiberC u w/u:=by
  rw [fiber_exact up]
  unfold mass spin cap
  have k:=cap_nonzero d
  unfold cap at k
  field_simp [k,up.ne',show 1+u≠0 by positivity]
  ring

theorem lapse_factor {u w x:ℝ}(up:0<u)(d:0<nonext u w)(xn:x≠0):
    lapse u w x=(x-u)*quadratic u w x/x^2:=by
  unfold lapse quadratic
  rw [horizon_mass_identity up d]
  field_simp [xn,up.ne']
  <;>ring

theorem horizon_zero {u w:ℝ}(up:0<u)(d:0<nonext u w):lapse u w u=0:=by
  rw [lapse_factor up d up.ne'];ring

theorem horizon_quadratic {u w:ℝ}(up:0<u)(d:0<nonext u w):
    quadratic u w u=u*(1+u)*nonext u w/cap u w:=by
  unfold quadratic
  rw [fiber_exact up]
  unfold nonext cap
  have k:=cap_nonzero d
  unfold cap at k
  field_simp [k,up.ne']
  <;>ring

theorem exterior_positive {u w x:ℝ}(up:0<u)(d:0<nonext u w)(hx:u<x):0<lapse u w x:=by
  have xp:0<x:=lt_trans up hx
  rw [lapse_factor up d xp.ne']
  have q:0<quadratic u w u:=by rw [horizon_quadratic up d];exact div_pos (by positivity) (cap_positive d)
  have e:quadratic u w x-quadratic u w u=(x-u)*(x+2*u+1):=by unfold quadratic;ring
  have p:=mul_pos (sub_pos.mpr hx) (show 0<x+2*u+1 by positivity)
  have qe:0<quadratic u w x:=by linarith
  exact div_pos (mul_pos (sub_pos.mpr hx) qe) (by positivity)

theorem dragging_num {u w:ℝ}(up:0<u)(d:0<nonext u w):
    mass u w*spin u w=w*(u^2+fiberC u w):=by
  rw [fiber_exact up]
  unfold mass spin cap
  have k:=cap_nonzero d
  unfold cap at k
  field_simp [k,show 1+u≠0 by positivity]
  ring

theorem horizon_dragging {u w:ℝ}(up:0<u)(d:0<nonext u w):dragging u w u=w:=by
  unfold dragging
  rw [dragging_num up d]
  have e:0<u^2+fiberC u w:=add_pos_of_pos_of_nonneg (sq_pos_of_pos up) (fiber_nonneg up d)
  field_simp [e.ne']

theorem horizon_squashing {u w:ℝ}(up:0<u)(d:0<nonext u w):squashing u w u=(1+u)/cap u w:=by
  unfold squashing
  rw [fiber_exact up]
  unfold cap
  have k:=cap_nonzero d
  unfold cap at k
  field_simp [k,up.ne'];ring

#print axioms spin_subAdS
#print axioms horizon_zero
#print axioms exterior_positive
#print axioms horizon_dragging
#print axioms horizon_squashing
end AdS5CFT4.Moduli.EqualSpin
