import AdS5CFT4.Gauge.RNChaosLapse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The charged horizon has an explicit regularized tortoise
primitive with true local integral. Remove the actual simple
root singularity before differentiating and inverting the
Kruskal chart. No list of polynomial roots or special-function
ansatz is needed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real Filter Set MeasureTheory
open scoped Topology Interval
def regularNumer(e u:ℝ):ℝ:=
  -u^4+(2-2*e)*u^3+(1-2*e)*u^2-2*e*u-e
def regularDen(e u:ℝ):ℝ:=2*kap e*(u+1)*(u^4+u^2-e)
def regularKernel(e u:ℝ):ℝ:=regularNumer e u/regularDen e u
def regularPart(e u:ℝ):ℝ:=∫x in (1:ℝ)..u,regularKernel e x
def tortoise(e u:ℝ):ℝ:=log (u-1)/(2*kap e)+regularPart e u
theorem regular_den_pos {e u:ℝ}(ep:e<2)(up:1≤u):0<regularDen e u:=by
  unfold regularDen
  have h:0<kap e:=sub_pos.mpr ep
  exact mul_pos (mul_pos (mul_pos (by norm_num) h) (by linarith)) (radial_den_pos ep up)
theorem regular_kernel_correct {e u:ℝ}(ep:e<2)(up:1<u):
    regularKernel e u=1/lapse e u-1/(2*kap e*(u-1)):=by
  have kp:0<kap e:=sub_pos.mpr ep
  have fp:=exterior_lapse ep up
  have dp:=regular_den_pos ep up.le
  have rp:0<u:=by linarith
  have gp:=radial_den_pos ep up.le
  let Q:=u^4+u^2-e
  have Q0:Q≠0:=gp.ne'
  rw [factor_lapse e rp]
  change regularNumer e u/(2*kap e*(u+1)*Q)=
    1/((u-1)*((u+1)*Q/u^4))-1/(2*kap e*(u-1))
  field_simp [rp.ne',kp.ne',(sub_pos.mpr up).ne',Q0,show u+1≠0 by linarith]
  unfold Q regularNumer kap
  ring
theorem regular_kernel_cont {e u:ℝ}(ep:e<2)(up:1≤u):ContinuousAt (regularKernel e) u:=by
  have A:ContinuousAt (regularNumer e) u:=by unfold regularNumer;fun_prop
  have B:ContinuousAt (regularDen e) u:=by unfold regularDen kap;fun_prop
  exact A.div B (regular_den_pos ep up).ne'
theorem true_regular_strict {e u:ℝ}(ep:e<2)(up:1≤u):HasStrictDerivAt (regularPart e) (regularKernel e u) u:=by
  have C:ContinuousOn (regularKernel e) (Icc 1 u):=fun x hx=>(regular_kernel_cont ep hx.1).continuousWithinAt
  have J:IntervalIntegrable (regularKernel e) volume 1 u:=by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le up]
  have M:Measurable (regularKernel e):=by unfold regularKernel regularDen regularNumer kap;fun_prop
  exact intervalIntegral.integral_hasStrictDerivAt_right J M.stronglyMeasurable.stronglyMeasurableAtFilter
    (regular_kernel_cont ep up)
theorem tortoise_jet {e u:ℝ}(ep:e<2)(up:1<u):HasDerivAt (tortoise e) (1/lapse e u) u:=by
  have D:=((Real.hasDerivAt_log (sub_pos.mpr up).ne').comp u ((hasDerivAt_id' u).sub_const 1)).div_const (2*kap e)
  apply (D.fun_add (true_regular_strict ep up.le).hasDerivAt).congr_deriv
  rw [regular_kernel_correct ep up]
  field_simp [(sub_pos.mpr up).ne',(sub_pos.mpr ep).ne',(exterior_lapse ep up).ne']
  ring
theorem regular_at_horizon(e:ℝ):regularPart e 1=0:=by simp [regularPart]
#print axioms true_regular_strict
#print axioms tortoise_jet
end AdS5CFT4.Gauge.RNChaos
