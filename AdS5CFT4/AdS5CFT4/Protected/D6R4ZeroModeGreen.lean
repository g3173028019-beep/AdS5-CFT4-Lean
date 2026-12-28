import AdS5CFT4.Protected.D6R4ZeroModeWeak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.D6R4Pair
open MeasureTheory Set Filter Function Real
open scoped Topology
def first(f:ℝ→ℝ)(y:ℝ):ℝ:=(-3*A f y/y^4+4*y^3*B f y)/7
def second(f:ℝ→ℝ)(y:ℝ):ℝ:=(12*A f y/y^5+12*y^2*B f y-7*f y/y^4)/7
lemma A_jet{f:ℝ→ℝ}(hf:Integrable f mu)(hc:ContinuousOn f (Ioi 0)){y:ℝ}(hy:0<y):HasDerivAt (A f) (f y) y:=by
 apply intervalIntegral.integral_hasDerivAt_right
 · have I:IntegrableOn f (Ioi (0:ℝ)) volume:=hf
   exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).2 (I.mono_set (fun t ht=>ht.1))
 · exact hc.stronglyMeasurableAtFilter isOpen_Ioi y hy
 · exact hc.continuousAt (Ioi_mem_nhds hy)
lemma B_jet{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t)(hc:ContinuousOn f (Ioi 0)){y:ℝ}(hy:0<y):HasDerivAt (B f) (-wt f y) y:=by
 let a:=y/2
 have ha:0<a:=by positivity
 have hb:a<y:=by dsimp[a];linarith
 have I:=tail_integrable hf hn ha
 have C:ContinuousOn (wt f) (Ioi 0):=hc.div (continuous_id.pow 7).continuousOn (fun x hx=>by change x^7≠0;exact pow_ne_zero 7 (ne_of_gt (mem_Ioi.mp hx)))
 have J:IntervalIntegrable (wt f) volume a y:=(intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 (I.mono_set (fun t ht=>ht.1))
 have D:=intervalIntegral.integral_hasDerivAt_right J (C.stronglyMeasurableAtFilter isOpen_Ioi y hy) (C.continuousAt (Ioi_mem_nhds hy))
 apply (D.const_sub (B f a)).congr_of_eventuallyEq
 filter_upwards [lt_mem_nhds hb] with t ht
 unfold B
 have E:=intervalIntegral.integral_Ioi_sub_Ioi I ht.le
 linarith only [E]
lemma response_jet{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t)(hc:ContinuousOn f (Ioi 0)){y:ℝ}(hy:0<y):HasDerivAt (response f) (first f y) y:=by
 have P:=A_jet hf hc hy
 have Q:=B_jet hf hn hc hy
 have D:=((P.fun_div (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy.ne')).add ((hasDerivAt_pow 4 y).mul Q)).div_const 7
 convert D using 1
 · funext x; rfl
 · unfold first wt;field_simp [hy.ne'] <;>ring
lemma first_jet{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t)(hc:ContinuousOn f (Ioi 0)){y:ℝ}(hy:0<y):HasDerivAt (first f) (second f y) y:=by
 have P:=A_jet hf hc hy
 have Q:=B_jet hf hn hc hy
 have D:=(((P.const_mul (-3)).fun_div (hasDerivAt_pow 4 y) (pow_ne_zero 4 hy.ne')).add (((hasDerivAt_pow 3 y).const_mul 4).mul Q)).div_const 7
 convert D using 1
 · funext x; rfl
 · unfold second wt;field_simp [hy.ne'] <;>ring
theorem original_zero_mode{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t)(hc:ContinuousOn f (Ioi 0)){y:ℝ}(hy:0<y):
 y^2*deriv (deriv (response f)) y-12*response f y= -f y/y^2:=by
 have E:deriv (response f)=ᶠ[𝓝 y]first f:=by filter_upwards [lt_mem_nhds hy] with t ht using (response_jet hf hn hc ht).deriv
 have H : deriv (deriv (response f)) y=second f y := ((first_jet hf hn hc hy).congr_of_eventuallyEq E).deriv
 rw [H]
 unfold second response;field_simp [hy.ne'] <;>ring
#print axioms original_zero_mode
end AdS5CFT4.Protected.D6R4Pair
