import AdS5CFT4.Gauge.HydroTailFrequencyRemainder
/-! General reuse of the already measured cosine envelope:
any measurable physical oscillatory tail bounded by B/t² yields
o(sqrt Ω) in the frequency-subtracted response. This is a pure
mathematical utility, independent of stress or current projectors. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
def remainderTransform(R:ℝ→ℝ)(ω:ℝ):ℝ:=∫t in Ioi (0:ℝ),(cos (ω*t)-1)*R t
theorem generic_freq_point {R:ℝ→ℝ}{B ω t:ℝ}(hB:0≤B)(hω:0<ω)(ht:0<t)
    (bound:|R t|≤B/t^2):|(cos (ω*t)-1)*R t|≤envelope B ω t:=by
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  calc _=(1-cos (ω*t))*|R t|:=by ring
       _≤(1-cos (ω*t))*(B/t^2):=mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr (cos_le_one _))
       _=B*((1-cos (ω*t))/t^2):=by ring
       _≤_:=by
         have H:=mul_le_mul_of_nonneg_left (cosine_sub_bound hω ht) hB
         unfold envelope;convert H using 1;ring
theorem generic_freq_bound {R:ℝ→ℝ}(M:Measurable R){B ω:ℝ}(hB:0≤B)(hω:0<ω)
    (bound:∀t>0,|R t|≤B/t^2):
    IntegrableOn (fun t=>(cos (ω*t)-1)*R t) (Ioi 0)∧
    |remainderTransform R ω|≤5*π*B*ω/4:=by
  have I:IntegrableOn (envelope B ω) (Ioi 0):=(envelope_int hω).1
  have J:IntegrableOn (fun t=>(cos (ω*t)-1)*R t) (Ioi 0):=by
    apply I.mono' ((show Measurable (fun t:ℝ=>cos (ω*t)-1) by fun_prop).mul M).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact generic_freq_point hB hω ht (bound t ht)
  refine ⟨J,?_⟩
  unfold remainderTransform
  calc _≤∫t in Ioi (0:ℝ),|(cos (ω*t)-1)*R t|:=by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
           (f:=fun t=>(cos (ω*t)-1)*R t) (μ:=volume.restrict (Ioi 0))
       _≤∫t in Ioi (0:ℝ),envelope B ω t:=by
        apply integral_mono_ae J.abs I
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact generic_freq_point hB hω ht (bound t ht)
       _=_:=(envelope_int hω).2

theorem generic_freq_small {R:ℝ→ℝ}(M:Measurable R){B:ℝ}(hB:0≤B)
    (bound:∀t>0,|R t|≤B/t^2):
    Tendsto (fun ω=>remainderTransform R ω/sqrt ω) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:ContinuousAt (fun ω:ℝ=>5*π*B/4*sqrt ω) 0:=by fun_prop
  have C:Tendsto (fun ω:ℝ=>5*π*B/4*sqrt ω) (𝓝[>] 0) (𝓝 0):=by
    simpa using A.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ C
  filter_upwards [self_mem_nhdsWithin] with ω (hω:0<ω)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sqrt_pos.2 hω)]
  calc _≤(5*π*B*ω/4)/sqrt ω:=
        div_le_div_of_nonneg_right (generic_freq_bound M hB hω bound).2 (sqrt_pos.2 hω).le
       _=_:=by
        field_simp [sqrt_ne_zero'.mpr hω]
        rw [sq_sqrt hω.le] <;>ring
#print axioms generic_freq_bound
#print axioms generic_freq_small
end AdS5CFT4.Gauge.HydroTail
