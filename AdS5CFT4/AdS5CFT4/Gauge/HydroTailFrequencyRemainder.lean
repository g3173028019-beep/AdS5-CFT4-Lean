import AdS5CFT4.Gauge.HydroTailTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
/-! The true oscillating shear/sound and sound/sound contributions
give an o(sqrt ω) subtracted frequency response, not just an
assumption that oscillations can be discarded. The t^-2 bound
from the original oscillatory integral is globally sufficient
after the (cos ωt−1) subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
theorem cosine_sub_bound {ω t:ℝ}(hω:0<ω)(ht:0<t):
    (1-cos (ω*t))/t^2≤(5/2:ℝ)*ω^2/(1+(ω*t)^2):=by
  have A:1-cos (ω*t)≤(ω*t)^2/2:=by linarith [one_sub_sq_div_two_le_cos (x:=ω*t)]
  have B:1-cos (ω*t)≤2:=by linarith [neg_one_le_cos (ω*t)]
  by_cases H:(ω*t)^2≤4
  · calc _≤((ω*t)^2/2)/t^2:=div_le_div_of_nonneg_right A (by positivity)
         _=ω^2/2:=by field_simp [ht.ne'] <;>ring
         _≤_:=by
            apply (le_div_iff₀ (by positivity:0<1+(ω*t)^2)).mpr
            nlinarith [mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr H)]
  · have H':4≤(ω*t)^2:=le_of_not_ge H
    calc _≤2/t^2:=div_le_div_of_nonneg_right B (by positivity)
         _≤_:=by
            apply (div_le_div_iff₀ (by positivity:0<t^2) (by positivity:0<1+(ω*t)^2)).mpr
            nlinarith [H']

theorem remainderSize_nonneg {D Ds c:ℝ}(hc:0<c)(T:ℝ):0≤remainderSize T D Ds c:=by
  unfold remainderSize
  positivity [oscBound_nonneg (D+Ds),oscBound_nonneg (2*Ds)]
theorem osc_measurable(a c:ℝ):Measurable (fun t:ℝ=>osc (a*t) (c*t)):=by
  have M:Measurable (fun v:ℝ×ℝ=>moment (a*v.1) 2 v.2*cos (c*v.1*v.2)):=by
    unfold moment gauss;fun_prop
  exact (M.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
theorem correction_measurable(T D Ds c:ℝ):Measurable (correction T D Ds c):=by
  unfold correction
  exact (((osc_measurable (D+Ds) c).const_mul _).add
    ((osc_measurable (2*Ds) (2*c)).const_mul _)).const_mul _
def envelope(B ω t:ℝ):ℝ:=B*(5/2)*ω^2/(1+(ω*t)^2)
theorem envelope_int {B ω:ℝ}(hω:0<ω):
    IntegrableOn (envelope B ω) (Ioi 0) ∧
    (∫t in Ioi (0:ℝ),envelope B ω t)=5*π*B*ω/4:=by
  have I:Integrable (fun t:ℝ=>(1+(ω*t)^2)⁻¹):=
    (integrable_comp_mul_left_iff (fun u:ℝ=>(1+u^2)⁻¹) hω.ne').mpr integrable_inv_one_add_sq
  have E:envelope B ω=(fun t=>B*(5/2)*ω^2*((1+(ω*t)^2)⁻¹)):=by
    funext t;unfold envelope;ring
  constructor
  · rw [E];exact (I.const_mul _).integrableOn
  · rw [E,integral_const_mul,integral_comp_mul_left_Ioi (fun u:ℝ=>(1+u^2)⁻¹) 0 hω]
    simp [smul_eq_mul];field_simp [hω.ne'] <;>ring
def oscResponse(T D Ds c ω:ℝ):ℝ:=∫t in Ioi (0:ℝ),(cos (ω*t)-1)*correction T D Ds c t
theorem pointwise_freq_bound {D Ds c ω t:ℝ}(hD:0<D)(hDs:0<Ds)(hc:0<c)(hω:0<ω)(ht:0<t)(T:ℝ):
    |(cos (ω*t)-1)*correction T D Ds c t|≤envelope (remainderSize T D Ds c) ω t:=by
  have B:=remainderSize_nonneg (D:=D) (Ds:=Ds) hc T
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  have E:-(cos (ω*t)-1)=1-cos (ω*t):=by ring
  rw [E]
  calc _≤(1-cos (ω*t))*(remainderSize T D Ds c/t^2):=
        mul_le_mul_of_nonneg_left (true_remainder hD hDs hc ht T) (sub_nonneg.mpr (cos_le_one _))
       _=remainderSize T D Ds c*((1-cos (ω*t))/t^2):=by ring
       _≤_:=by
        have H:=mul_le_mul_of_nonneg_left (cosine_sub_bound hω ht) B
        unfold envelope;convert H using 1;ring
theorem actual_freq_remainder_bound {D Ds c ω:ℝ}(hD:0<D)(hDs:0<Ds)(hc:0<c)(hω:0<ω)(T:ℝ):
    IntegrableOn (fun t:ℝ=>(cos (ω*t)-1)*correction T D Ds c t) (Ioi 0)∧
    |oscResponse T D Ds c ω|≤5*π*remainderSize T D Ds c*ω/4:=by
  have I:IntegrableOn (envelope (remainderSize T D Ds c) ω) (Ioi 0):=(envelope_int hω).1
  have M:Measurable (fun t:ℝ=>(cos (ω*t)-1)*correction T D Ds c t):=
    (show Measurable (fun t:ℝ=>cos (ω*t)-1) by fun_prop).mul (correction_measurable T D Ds c)
  have J:IntegrableOn (fun t:ℝ=>(cos (ω*t)-1)*correction T D Ds c t) (Ioi 0):=by
    apply I.mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact pointwise_freq_bound hD hDs hc hω ht T
  refine ⟨J,?_⟩
  unfold oscResponse
  calc _≤∫t in Ioi (0:ℝ),|(cos (ω*t)-1)*correction T D Ds c t|:=by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun t=>(cos (ω*t)-1)*correction T D Ds c t) (μ:=volume.restrict (Ioi 0))
       _≤∫t in Ioi (0:ℝ),envelope (remainderSize T D Ds c) ω t:=by
        apply integral_mono_ae J.abs I
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact pointwise_freq_bound hD hDs hc hω ht T
       _=_:=(envelope_int hω).2
theorem actual_osc_negligible {D Ds c:ℝ}(hD:0<D)(hDs:0<Ds)(hc:0<c)(T:ℝ):
    Tendsto (fun ω=>oscResponse T D Ds c ω/sqrt ω) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:ContinuousAt (fun ω:ℝ=>5*π*remainderSize T D Ds c/4*sqrt ω) 0:=by fun_prop
  have B:Tendsto (fun ω:ℝ=>5*π*remainderSize T D Ds c/4*sqrt ω) (𝓝[>] 0) (𝓝 0):=by
    simpa using A.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ B
  filter_upwards [self_mem_nhdsWithin] with ω (hω:0<ω)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sqrt_pos.2 hω)]
  calc _≤(5*π*remainderSize T D Ds c*ω/4)/sqrt ω:=
        div_le_div_of_nonneg_right (actual_freq_remainder_bound hD hDs hc hω T).2 (sqrt_pos.2 hω).le
       _=_:=by
        field_simp [sqrt_ne_zero'.mpr hω]
        rw [sq_sqrt hω.le] <;>ring
#print axioms actual_freq_remainder_bound
#print axioms actual_osc_negligible
end AdS5CFT4.Gauge.HydroTail
