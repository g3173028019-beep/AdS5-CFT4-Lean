import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! # Reconstructed first-order five-dimensional fluid/gravity profile
The genuine ingoing unit-horizon solution is normalized by its UV value.
The closed logarithm/arctangent expression and its precise first nonlocal
coefficient are independently differentiated, not imported from AdS4.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Filter Set MeasureTheory
open scoped Topology
def Fc (t:ℝ):=log (1+t)/2+log (1+t^2)/4+arctan t/2
def F (r:ℝ):=Fc (1/r)
def D (r:ℝ):= -(r^2+r+1)/(r*(r+1)*(r^2+1))
def w (r:ℝ):=r*(r^4-1)
theorem Fc0:Fc 0=0:=by simp [Fc]
theorem Fc_d {t:ℝ} (h:0≤t):HasDerivAt Fc ((1+t+t^2)/((1+t)*(1+t^2))) t:=by
  have a:HasDerivAt (fun x:ℝ=>1+x) 1 t:=(hasDerivAt_id t).const_add 1
  have b:HasDerivAt (fun x:ℝ=>1+x^2) (2*t) t:=by simpa using (hasDerivAt_pow 2 t).const_add 1
  have d:=(((a.log (by positivity)).div_const 2).add ((b.log (by positivity)).div_const 4)).add ((hasDerivAt_arctan t).div_const 2)
  apply d.congr_deriv;field_simp [show 1+t≠0 by positivity,show 1+t^2≠0 by positivity] <;>ring
theorem F_d {r:ℝ} (h:0<r):HasDerivAt F (D r) r:=by
  have d:HasDerivAt (fun x:ℝ=>1/x) (-1/r^2) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id r) h.ne').congr_deriv;simp [id_eq] <;>ring
  apply ((Fc_d (one_div_nonneg.mpr h.le)).comp r d).congr_deriv
  unfold D;field_simp [h.ne',show r+1≠0 by positivity,show r^2+1≠0 by positivity] <;>ring
theorem momentum (r:ℝ) (h:0<r):w r*D r=1-r^3:=by
  unfold w D;field_simp [h.ne',show r+1≠0 by positivity,show r^2+1≠0 by positivity] <;>ring
theorem first_original (r:ℝ) (h:0<r):HasDerivAt (fun r=>w r*deriv F r) (-3*r^2) r:=by
  have d:HasDerivAt (fun x:ℝ=>1-x^3) (-3*r^2) r:=by simpa using (hasDerivAt_pow 3 r).const_sub 1
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with x hx
  rw [(F_d (show 0<x from hx)).deriv,momentum x hx]
theorem first_coefficient:Tendsto (fun t:ℝ=>(Fc t-t)/t^4) (𝓝[>] 0) (𝓝 (- (1/4:ℝ))):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t=> -t^3/((1+t)*(1+t^2))) (g':=fun t=>4*t^3)
  · filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
    apply ((Fc_d h.le).sub (hasDerivAt_id t)).congr_deriv
    field_simp [show 1+t≠0 by positivity,show 1+t^2≠0 by positivity] <;>ring
  · filter_upwards with t;simpa using hasDerivAt_pow 4 t
  · filter_upwards [self_mem_nhdsWithin] with t (h:0<t);positivity
  · have c:ContinuousAt (fun t:ℝ=>Fc t-t) 0:=((Fc_d (by norm_num)).sub (hasDerivAt_id 0)).continuousAt
    simpa [Fc0] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have c:ContinuousAt (fun t:ℝ=>t^4) 0:=by fun_prop
    simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have c:ContinuousAt (fun t:ℝ=> -1/(4*((1+t)*(1+t^2)))) 0:=by fun_prop (disch:=norm_num)
    have L:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    norm_num at L;apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
    field_simp [h.ne',show 1+t≠0 by positivity,show 1+t^2≠0 by positivity] <;>ring
theorem horizon_F : deriv F 1= -3/4:=by rw [(F_d (by norm_num:0<(1:ℝ))).deriv];norm_num [D]
#print axioms first_original
#print axioms first_coefficient
end AdS5CFT4.Gauge.FluidGravity

