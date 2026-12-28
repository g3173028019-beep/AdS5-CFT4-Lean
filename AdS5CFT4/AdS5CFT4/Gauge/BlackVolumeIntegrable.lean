import AdS5CFT4.Gauge.BlackVolumeSlice
/-! Genuine local and UV integrability of the advanced-time
quadrature of the selected volume branch. It is smooth at the
horizon for P>0 (no static-time pole in this EF chart). -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set Filter MeasureTheory
open scoped Interval Topology
def quarter(x:ℝ):ℝ:=sqrt (sqrt x)
theorem quarter_pow {x:ℝ}(hx:0≤x):quarter x^4=x:=by simpa [rad,quarter] using (rad_pow4 (b:=0) (x:=x) (by simpa))
theorem quarter_eq_rpow {x:ℝ}(hx:0≤x):quarter x=x^(1/4:ℝ):=by
  unfold quarter
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hx]
  norm_num
theorem tail_identity {x:ℝ}(hx:0<x):1/(x*quarter x)=x^(-5/4:ℝ):=by
  rw [quarter_eq_rpow hx.le,show x*x^(1/4:ℝ)=x^(5/4:ℝ) by
    calc x*x^(1/4:ℝ)=x^(1:ℝ)*x^(1/4:ℝ):=by rw [Real.rpow_one]
         _=_:=by rw [←Real.rpow_add hx];norm_num]
  rw [show (-5/4:ℝ)= -(5/4:ℝ) by ring,Real.rpow_neg hx.le,one_div]
theorem rad_large {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:1<x):
    quarter x≤rad b x∧rad b x^3≤2*x/rad b x:=by
  have B:0<b:=by linarith [hb.1]
  have A:0<rad b x:=rad_pos (by linarith)
  refine ⟨?_,?_⟩
  · unfold quarter rad
    exact sqrt_le_sqrt (sqrt_le_sqrt (by linarith))
  · apply (le_div_iff₀ A).2
    rw [←pow_succ,rad_pow4 (by linarith)]
    linarith [hb.2]
theorem rad_small {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:x∈Ioo (0:ℝ) 1):
    rad b x^3≤2:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1,hx.1])
  by_cases H:rad b x≤1
  · have P:rad b x^3≤1:=by simpa using pow_le_pow_left₀ A.le H 3
    linarith
  · have P:rad b x^3≤rad b x^4:=by
      rw [show rad b x^4=rad b x^3*rad b x by ring]
      exact le_mul_of_one_le_right (pow_nonneg A.le 3) (le_of_lt (not_le.mp H))
    rw [rad_pow4 (by linarith [hb.1,hx.1])] at P
    linarith [hb.2,hx.2]
theorem discr_ge_sq {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):x≤sqrt (discr b x):=by
  have H:x^2≤discr b x:=by unfold discr;nlinarith [mul_nonneg hx.le (show 0≤2*b-1 by linarith [hb.1])]
  simpa [sqrt_sq hx.le] using sqrt_le_sqrt H
theorem time_positive {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):0<timeKernel b x:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  unfold timeKernel
  positivity [mom_pos hb,discr_pos hb hx]
theorem time_meas(b:ℝ):Measurable (timeKernel b):=by unfold timeKernel rad discr mom;fun_prop
theorem time_small_bound {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:x∈Ioo (0:ℝ) 1):
    timeKernel b x≤(1/(2*sqrt (2*b-1)*mom b))*x^(-(1/2):ℝ):=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1,hx.1])
  have P:=mom_pos hb
  have D:=discr_pos hb hx.1
  have Q:0<2*b-1:=by linarith [hb.1]
  have S:sqrt x*sqrt (2*b-1)≤sqrt (discr b x):=by
    rw [←sqrt_mul hx.1.le]
    apply sqrt_le_sqrt
    unfold discr
    nlinarith [sq_nonneg x]
  unfold timeKernel
  rw [Real.rpow_neg hx.1.le,←sqrt_eq_rpow]
  have C:0<sqrt x*sqrt (2*b-1):=by positivity [hx.1,Q]
  have E:0<sqrt (discr b x):=sqrt_pos.mpr D
  calc
    _≤2/(4*sqrt (discr b x)*(sqrt (discr b x)+mom b)):=div_le_div_of_nonneg_right (rad_small hb hx) (by positivity)
    _≤2/(4*(sqrt x*sqrt (2*b-1))*mom b):=by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      gcongr <;> linarith
    _=_:=by ring
theorem time_large_bound {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:1<x):
    timeKernel b x≤x^(-5/4:ℝ)/2:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have Z:0<x:=by linarith
  have P:=mom_pos hb
  have S:=discr_ge_sq hb Z
  have D:0<sqrt (discr b x):=sqrt_pos.mpr (discr_pos hb Z)
  have Q:0<quarter x:=by unfold quarter;positivity
  obtain ⟨R,H⟩:=rad_large hb hx
  unfold timeKernel
  calc
    _≤rad b x^3/(4*x*x):=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr <;> linarith
    _≤(2*x/rad b x)/(4*x*x):=div_le_div_of_nonneg_right H (by positivity)
    _=1/(x*rad b x)/2:=by field_simp [Z.ne',A.ne'] <;>ring
    _≤1/(x*quarter x)/2:=by gcongr
    _=_:=by rw [tail_identity Z]
theorem time_near_integrable {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    IntegrableOn (timeKernel b) (Ioc 0 1):=by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have A:IntervalIntegrable (fun t:ℝ=>t^(-(1/2):ℝ)) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have B:IntegrableOn (fun t:ℝ=>t^(-(1/2):ℝ)) (Ioo 0 1):=A.1.mono_set Ioo_subset_Ioc_self
  apply (B.const_mul (1/(2*sqrt (2*b-1)*mom b))).mono' (time_meas b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (time_positive hb hx.1).le]
  exact time_small_bound hb hx
theorem time_far_integrable {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    IntegrableOn (timeKernel b) (Ioi 1):=by
  have A:IntegrableOn (fun x:ℝ=>x^(-5/4:ℝ)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (A.div_const 2).mono' (time_meas b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (time_positive hb (zero_lt_one.trans hx)).le]
  exact time_large_bound hb hx
theorem all_time_integrable {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    IntegrableOn (timeKernel b) (Ioi 0):=by
  have H:Ioc (0:ℝ) 1∪Ioi 1=Ioi 0:=by
    ext x; constructor
    · rintro (h|h)
      · exact h.1
      · exact (show (0:ℝ)<1 by norm_num).trans (show 1<x from h)
    · intro h
      by_cases E:x≤1
      · exact Or.inl ⟨h,E⟩
      · exact Or.inr (not_le.mp E)
  rw [←H,integrableOn_union]
  exact ⟨time_near_integrable hb,time_far_integrable hb⟩
def timeCurve(b x:ℝ):ℝ:=∫u in 0..x,timeKernel b u
def timeTotal(b:ℝ):ℝ:=∫u in Ioi (0:ℝ),timeKernel b u
theorem actual_time_curve {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    HasDerivAt (timeCurve b) (timeKernel b x) x:=by
  have I:IntervalIntegrable (timeKernel b) volume 0 x:=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le |>.2 ((all_time_integrable hb).mono_set Ioc_subset_Ioi_self)
  have C:ContinuousAt (timeKernel b) x:=by
    have H:0<b+x:=by linarith [hb.1]
    have P:0<b*(1-b):=by have A:=mom_pos hb;exact mul_pos (by linarith [hb.1]) (sub_pos.mpr hb.2)
    have Q:0<x*(x+2*b-1):=discr_pos hb hx
    unfold timeKernel rad discr mom
    fun_prop (disch:=positivity)
  exact intervalIntegral.integral_hasDerivAt_right I (time_meas b).aestronglyMeasurable.stronglyMeasurableAtFilter C
theorem actual_time_limit {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    Tendsto (timeCurve b) atTop (𝓝 (timeTotal b)):=
  intervalIntegral_tendsto_integral_Ioi 0 (all_time_integrable hb) tendsto_id
#print axioms time_near_integrable
#print axioms all_time_integrable
#print axioms actual_time_curve
#print axioms actual_time_limit
end AdS5CFT4.Gauge.BlackVolume
