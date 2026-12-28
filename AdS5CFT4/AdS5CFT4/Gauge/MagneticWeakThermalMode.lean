import AdS5CFT4.Gauge.MagneticWeakLogChart
import AdS5CFT4.Gauge.MagneticFermi
/-! # Regular, source-free weak-field anisotropy on the neutral hot brane
The coefficient of B² in log(Z/W) has the normalizable solution Y, with
 (H⁴(eᵗ−1)Y′)'=1/32. Its height is computed using the already checked
Bose period from the charged Landau calculation; that spectral counting
and the present geometric response remain independent observables. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticGas MeasureTheory Set Filter Real Function
open scoped Topology Interval
def boseSmooth:=update bose1 0 1
theorem boseC:Continuous boseSmooth:=by
  apply continuous_iff_continuousAt.mpr;intro t;by_cases e:t=0
  · subst t;apply continuousAt_update_same.mpr
    have q:=((Real.hasDerivAt_exp 0).tendsto_slope);simp only [exp_zero] at q
    have z:=(q.inv₀ one_ne_zero);rw [inv_one] at z;apply z.congr';filter_upwards with x
    rw [slope_def_field,exp_zero,sub_zero];simp [bose1,div_eq_mul_inv,mul_comm]
  · apply (continuousAt_update_of_ne e).mpr
    have ne:Real.exp t≠1:=by intro h;apply e;apply Real.exp_injective;rw [h,Real.exp_zero]
    exact continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr ne)
theorem band_period:(∫v in Ioi 0,boseSmooth v)=π^2/6:=by
  rw [←MagneticGas.bose_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;simp [boseSmooth,update_of_ne (show t≠0 from (show 0<t from ht).ne')]
def etaShape (H t:ℝ):=((∫v in (0:ℝ)..t,boseSmooth v)-π^2/6)/(32*H^4)
theorem mode_jet (H t:ℝ):HasDerivAt (etaShape H) (boseSmooth t/(32*H^4)) t:=
  ((intervalIntegral.integral_hasDerivAt_right (boseC.intervalIntegrable 0 t) (boseC.stronglyMeasurableAtFilter ..) boseC.continuousAt).sub_const _).div_const _
theorem mode_Einstein {H t:ℝ} (p:0<H) (pt:0<t):
    HasDerivAt (fun v=>factor H (AdS5CFT4.Moduli.Black.lapse 1 H) id id v*deriv (etaShape H) v) (1/32) t:=by
  have eq:(fun v=>factor H (AdS5CFT4.Moduli.Black.lapse 1 H) id id v*deriv (etaShape H) v)=ᶠ[𝓝 t] (fun v=>v/32):=by
    filter_upwards [eventually_gt_nhds pt] with v pv
    rw [(neutral p v).1,(mode_jet H v).deriv,boseSmooth,update_of_ne pv.ne',bose1]
    field_simp [p.ne',(sub_pos.mpr (Real.one_lt_exp_iff.mpr pv)).ne'] <;>ring
  exact ((hasDerivAt_id' t).div_const 32).congr_of_eventuallyEq eq
theorem brane_endpoints {H:ℝ} (p:0<H):etaShape H 0= -π^2/(192*H^4) ∧
    Tendsto (etaShape H) atTop (𝓝 0):=by
  constructor
  · simp [etaShape];ring
  · have i:IntegrableOn boseSmooth (Ioi (0:ℝ)):=Integrable.of_integral_ne_zero (by rw [band_period];positivity)
    have L:=intervalIntegral_tendsto_integral_Ioi 0 i (tendsto_id (x:=atTop));rw [band_period] at L
    have E:=(L.sub_const (π^2/6)).div_const (32*H^4);rw [sub_self,zero_div] at E;apply E.congr';filter_upwards with t;rfl
#print axioms mode_Einstein
#print axioms brane_endpoints
end AdS5CFT4.Gauge.MagneticShear.WeakB
