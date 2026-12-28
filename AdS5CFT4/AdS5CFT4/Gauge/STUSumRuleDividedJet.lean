import AdS5CFT4.Gauge.STUSumRuleJets
import Mathlib.Analysis.Calculus.LHopital
/-! For a true second-order ordinary jet at the origin, the
continuously extended divided difference has the actual first
derivative. The proof uses genuine two-sided L'Hôpital rather than
differentiating an assumed asymptotic series. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement.Jet2
open Real Filter Set
open scoped Topology
def divided(f:ℝ→ℝ)(b u:ℝ):ℝ:=if u=0 then b else (f u-1)/u
theorem divided_jet {f:ℝ→ℝ}{b c:ℝ}(F:Jet2 f 1 b c):
    HasDerivAt (divided f b) c 0:=by
  have A:∀ᶠ x:ℝ in 𝓝[≠] 0,HasDerivAt (fun y=>f y-1-b*y) (deriv f x-b) x:=by
    filter_upwards [F.regular.filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))] with x hx
    simpa only [mul_one] using (hx.hasDerivAt.sub_const 1).fun_sub ((hasDerivAt_id' x).const_mul b)
  have B:∀ᶠ x:ℝ in 𝓝[≠] 0,HasDerivAt (fun y:ℝ=>y^2) (2*x) x:=Eventually.of_forall fun x=>by simpa using hasDerivAt_pow 2 x
  have N:∀ᶠ x:ℝ in 𝓝[≠] 0,2*x≠0:=by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (show x≠0 from hx)
  have Fn:ContinuousAt (fun y=>f y-1-b*y) 0:=((F.first.continuousAt.sub continuousAt_const).sub (continuousAt_const.mul continuousAt_id))
  have P:Tendsto (fun y=>f y-1-b*y) (𝓝[≠] 0) (𝓝 0):=by
    simpa [F.value] using Fn.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have Q:Tendsto (fun y:ℝ=>y^2) (𝓝[≠] 0) (𝓝 0):=by
    have C:ContinuousAt (fun y:ℝ=>y^2) 0:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have L:=F.second.tendsto_slope_zero
  have S:Tendsto (fun x=>(deriv f x-b)/(2*x)) (𝓝[≠] 0) (𝓝 c):=by
    have H:=L.div_const 2
    rw [mul_div_cancel_left₀ c (by norm_num: (2:ℝ)≠0)] at H
    apply H.congr'
    filter_upwards with x
    simp only [zero_add,F.first.deriv,smul_eq_mul]
    ring
  have T:=HasDerivAt.lhopital_zero_nhdsNE A B N P Q S
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have xn:x≠0:=hx
  simp [divided,xn,div_eq_mul_inv,smul_eq_mul]
  field_simp [xn]
  <;>ring
#print axioms divided_jet
end AdS5CFT4.Gauge.RenyiDisplacement.Jet2
