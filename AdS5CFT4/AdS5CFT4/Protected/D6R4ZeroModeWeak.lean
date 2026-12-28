import AdS5CFT4.Protected.D6R4BesselPointMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.D6R4Pair
open MeasureTheory Set Filter Function Real
open scoped Topology
def A(f:ℝ→ℝ)(y:ℝ):ℝ:=∫t in (0:ℝ)..y,f t
def wt(f:ℝ→ℝ)(t:ℝ):ℝ:=f t/t^7
def B(f:ℝ→ℝ)(y:ℝ):ℝ:=∫t in Ioi y,wt f t
def response(f:ℝ→ℝ)(y:ℝ):ℝ:=(A f y/y^3+y^4*B f y)/7
lemma tail_integrable{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t){y:ℝ}(hy:0<y):IntegrableOn (wt f) (Ioi y):=by
 have I0:IntegrableOn f (Ioi (0:ℝ)) volume:=hf
 have I:IntegrableOn f (Ioi y) volume:=I0.mono_set (Ioi_subset_Ioi hy.le)
 have M:AEStronglyMeasurable (wt f) (volume.restrict (Ioi y)):=by
   unfold wt
   exact (I.aestronglyMeasurable.aemeasurable.div ((continuous_id.pow 7).measurable.aemeasurable)).aestronglyMeasurable
 apply (I.mul_const (1/y^7)).mono' M
 filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi y) measurableSet_Ioi] with t ht
 have ht0:0<t:=lt_trans hy ht
 rw [wt,Real.norm_of_nonneg (div_nonneg (hn t ht0) (by positivity))]
 calc _≤f t/y^7:=div_le_div_of_nonneg_left (hn t ht0) (by positivity) (pow_le_pow_left₀ hy.le ht.le _)
  _=_:=by ring
lemma tail_bound{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t){y:ℝ}(hy:0<y):0≤y^7*B f y ∧ y^7*B f y≤∫t in Ioi y,f t:=by
 have H:=tail_integrable hf hn hy
 have I0:IntegrableOn f (Ioi (0:ℝ)) volume:=hf
 have I:IntegrableOn f (Ioi y) volume:=I0.mono_set (Ioi_subset_Ioi hy.le)
 unfold B
 rw [←integral_const_mul]
 constructor
 · apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi y) measurableSet_Ioi] with t ht
   unfold wt;have ht0:=lt_trans hy ht
   exact mul_nonneg (pow_nonneg hy.le _) (div_nonneg (hn t ht0) (pow_nonneg ht0.le _))
 · apply integral_mono_ae (H.const_mul _) I
   filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi y) measurableSet_Ioi] with t ht
   have ht0:=lt_trans hy ht
   unfold wt;rw [←mul_div_assoc]
   apply (div_le_iff₀ (pow_pos ht0 _)).2
   rw [mul_comm (f t)]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le ht.le 7) (hn t ht0)
theorem weak_coefficient{f:ℝ→ℝ}(hf:Integrable f mu)(hn:∀t>0,0≤f t):
 Tendsto (fun y=>y^3*response f y) atTop (𝓝 ((∫t,f t ∂mu)/7)):=by
 have Z:Tendsto (fun y=>y^7*B f y) atTop (𝓝 0):=by
  have tail0:Tendsto (fun y:ℝ=>∫t in Ioi y,f t) atTop (𝓝 0):=tendsto_integral_Ioi_zero (μ:=volume) (f:=f) (b:=id) tendsto_id
  apply squeeze_zero' _ _ tail0
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy using (tail_bound hf hn hy).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy using (tail_bound hf hn hy).2
 have T:=((intervalIntegral_tendsto_integral_Ioi (μ:=volume) (f:=f) (b:=id) 0 (show IntegrableOn f (Ioi (0:ℝ)) volume from hf) tendsto_id).add Z).div_const 7
 apply (show Tendsto (fun y=>(A f y+y^7*B f y)/7) atTop (𝓝 ((∫t,f t ∂mu)/7)) by simpa [A] using T).congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
 unfold response;field_simp [hy.ne'] <;>ring
def unitF(y:ℝ):ℝ:=y^2*neutralSource y
lemma unitF_i:Integrable unitF mu:=Integrable.of_integral_ne_zero (by rw [show (∫y,unitF y ∂mu)=16/(3*π^2) from unit_pair_moment];positivity)
lemma unitF_nn(y:ℝ):0≤unitF y:=by unfold unitF neutralSource;positivity
theorem unit_weak:Tendsto (fun y=>y^3*response unitF y) atTop (𝓝 (16/(21*π^2))):=by
 have T:=weak_coefficient unitF_i (fun t _=>unitF_nn t)
 rw [show (∫y,unitF y ∂mu)=16/(3*π^2) from unit_pair_moment] at T
 convert T using 1 <;>ring
#print axioms tail_bound
#print axioms weak_coefficient
#print axioms unit_weak
end AdS5CFT4.Protected.D6R4Pair
