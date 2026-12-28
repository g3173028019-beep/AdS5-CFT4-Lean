import AdS5CFT4.Gauge.KerrExtremeGeometry
import Mathlib.Topology.Order.Basic
/-! True near-horizon pullback of the original metric in the
corotating Hopf chart, with x=u+εR, t=L T/ε, ψ=ψtilde+wT/ε.
The finite angular shift is retained, not discarded as a pure
AdS2 product. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrExtreme
open AdS5CFT4.Moduli.EqualSpin
open Real Filter Set
open scoped Topology
abbrev Vec:=Fin 5→ℝ
def original(L u w x:ℝ)(v k:Vec):ℝ:=
  -lapse u w x/squashing u w x*v 0*k 0+
    L^2/(4*x*lapse u w x)*v 1*k 1+
    L^2*x*squashing u w x*(v 2-dragging u w x/L*v 0)*(k 2-dragging u w x/L*k 0)+
    L^2*x*(v 3*k 3+v 4*k 4)
def jac(L w e:ℝ)(v:Vec):Vec:=![L/e*v 0,e*v 1,v 2+w/e*v 0,v 3,v 4]
def pulled(L u w e R:ℝ)(v k:Vec):ℝ:=original L u w (scaledX u e R) (jac L w e v) (jac L w e k)
def scaledMetric(L u w e R:ℝ)(v k:Vec):ℝ:=
  L^2*(-lapseRate u w e R/squashing u w (scaledX u e R)*v 0*k 0+
    1/(4*scaledX u e R*lapseRate u w e R)*v 1*k 1+
    scaledX u e R*squashing u w (scaledX u e R)*
      (v 2+dragRate u w e R*v 0)*(k 2+dragRate u w e R*k 0)+
    scaledX u e R*(v 3*k 3+v 4*k 4))
theorem actual_pullback {L u w e R:ℝ}(hL:0<L)(hu:0<u)(h:nonext u w=0)(he:e≠0)
    (hx:0<scaledX u e R)(hR:0<R)(v k:Vec):
    pulled L u w e R v k=scaledMetric L u w e R v k:=by
  have D:0<(scaledX u e R)^2+fiberC u w:=by rw [extreme_fiber hu h];positivity
  have B:0<squashing u w (scaledX u e R):=by unfold squashing;rw [extreme_fiber hu h];positivity
  have F:0<lapseRate u w e R:=by unfold lapseRate;positivity
  have E:lapse u w (scaledX u e R)=e^2*lapseRate u w e R:=by
    have Z:=lapse_pull hu h hx.ne' he
    exact (div_eq_iff (pow_ne_zero _ he)).1 Z |>.trans (mul_comm _ _)
  have Z:w-dragging u w (scaledX u e R)=e*dragRate u w e R:=
    (div_eq_iff he).1 (drag_pull hu h he D.ne') |>.trans (mul_comm _ _)
  unfold pulled original jac scaledMetric
  norm_num
  have M(t:Vec):t 2+w/e*t 0-dragging u w (scaledX u e R)/L*(L/e*t 0)=t 2+dragRate u w e R*t 0:=by
    calc
      _=t 2+(w-dragging u w (scaledX u e R))/e*t 0:=by field_simp [hL.ne',he] <;>ring
      _=_:=by rw [Z];field_simp [he]
  rw [show v 2+w/e*v 0-dragging u w (scaledX u e R)/L*(L/e*v 0)=_ from M v,
      show k 2+w/e*k 0-dragging u w (scaledX u e R)/L*(L/e*k 0)=_ from M k,E]
  field_simp [he,hx.ne',F.ne',B.ne'] <;>ring
def radiusSq(u:ℝ):ℝ:=u/(4*(3*u+1))
def timeCoef(u:ℝ):ℝ:=(3*u+1)/(2*u^2*(u+1))
def fiberSq(u:ℝ):ℝ:=2*u*(u+1)
def shiftCoef(u w:ℝ):ℝ:=w/(u*(u+1))
def limitMetric(L u w R:ℝ)(v k:Vec):ℝ:=
  L^2*(-timeCoef u*R^2*v 0*k 0+radiusSq u/R^2*v 1*k 1+
    fiberSq u*(v 2+shiftCoef u w*R*v 0)*(k 2+shiftCoef u w*R*k 0)+u*(v 3*k 3+v 4*k 4))
theorem scaled_zero {L u w R:ℝ}(hu:0<u)(h:nonext u w=0)(hp:0<R)(v k:Vec):
    scaledMetric L u w 0 R v k=limitMetric L u w R v k:=by
  unfold scaledMetric limitMetric
  rw [lapseRate_zero,dragRate_zero hu h]
  simp only [scaledX,zero_mul,add_zero]
  rw [extreme_horizon_sq hu h]
  unfold timeCoef radiusSq fiberSq shiftCoef
  field_simp [hu.ne',hp.ne',show u+1≠0 by positivity,show 3*u+1≠0 by positivity] <;>ring
theorem scaled_cont {L u w R:ℝ}(hu:0<u)(h:nonext u w=0)(hp:0<R)(v k:Vec):
    ContinuousAt (fun e=>scaledMetric L u w e R v k) 0:=by
  have X:Continuous (fun e=>scaledX u e R):=by unfold scaledX;fun_prop
  have X0:scaledX u 0 R≠0:=by simpa [scaledX] using hu.ne'
  have F:ContinuousAt (fun e=>lapseRate u w e R) 0:=by
    unfold lapseRate
    exact (continuous_const.mul ((X.add_const (2*u)).add_const 1)).continuousAt.div
      (X.pow 2).continuousAt (pow_ne_zero _ X0)
  have B:ContinuousAt (fun e=>squashing u w (scaledX u e R)) 0:=by
    unfold squashing
    have P:ContinuousAt (fun e=>fiberC u w/(scaledX u e R)^2) 0:=by
      apply (continuous_const.continuousAt.div (X.pow 2).continuousAt)
      change (scaledX u 0 R)^2≠0
      exact pow_ne_zero 2 X0
    exact P.const_add 1
  have B0:squashing u w (scaledX u 0 R)≠0:=by
    simp only [scaledX,zero_mul,add_zero]
    rw [extreme_horizon_sq hu h];positivity
  have D:ContinuousAt (fun e=>dragRate u w e R) 0:=by
    unfold dragRate
    have N:(scaledX u 0 R)^2+fiberC u w≠0:=by
      rw [extreme_fiber hu h];simp [scaledX];positivity
    exact (continuous_const.mul (X.add_const u)).continuousAt.div
      ((X.pow 2).add_const (fiberC u w)).continuousAt N
  have A:ContinuousAt (fun e=>1/(4*scaledX u e R*lapseRate u w e R)) 0:=by
    have F0:lapseRate u w 0 R≠0:=by rw [lapseRate_zero];positivity
    apply continuous_const.continuousAt.div ((continuous_const.mul X).continuousAt.mul F)
    change (4:ℝ)*scaledX u 0 R*lapseRate u w 0 R≠0
    exact mul_ne_zero (mul_ne_zero (by norm_num) X0) F0
  unfold scaledMetric
  exact ((((F.neg.div B B0).mul continuous_const.continuousAt).mul continuous_const.continuousAt).add
    ((A.mul continuous_const.continuousAt).mul continuous_const.continuousAt) |>.add
    (((X.continuousAt.mul B).mul ((D.mul continuous_const.continuousAt).const_add _)).mul
      ((D.mul continuous_const.continuousAt).const_add _)) |>.add
    (X.continuousAt.mul continuous_const.continuousAt)).const_mul _
theorem actual_limit {L u w R:ℝ}(hL:0<L)(hu:0<u)(h:nonext u w=0)(hp:0<R)(v k:Vec):
    Tendsto (fun e=>pulled L u w e R v k) (𝓝[>] (0:ℝ)) (𝓝 (limitMetric L u w R v k)):=by
  have D:=(scaled_cont (L:=L) hu h hp v k).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [scaled_zero hu h hp] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  have E:0<e:=he
  exact (actual_pullback hL hu h E.ne' (by unfold scaledX;positivity) hp v k).symm
#print axioms actual_pullback
#print axioms actual_limit
end AdS5CFT4.Gauge.KerrExtreme
