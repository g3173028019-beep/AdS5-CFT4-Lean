import AdS5CFT4.Gauge.ShearComplexJostMode
import AdS5CFT4.Gauge.ShearComplexExponentialBound
/-! Quantitative uniform q-variation of the actual triangular horizon
kernel on its closed compact radial band. The unbounded optical
separation is explicitly retained in its derivative; damping controls
that derivative uniformly all the way to the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S)
open scoped Topology
def opticalGap (B:Band) (t y:ℝ):ℝ:=2*(T (rad B y)-T (rad B t))
def actualKernel (q:ℂ) (B:Band) (t y:ℝ):ℂ:=growC q B t*decayC q B y
def kernelDerivative (q:ℂ) (B:Band) (t y:ℝ):ℂ:=
  if t<1 then if y<1 then dampDerivative q (opticalGap B t y) else 0 else 0
theorem gap_nonneg (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y) (y1:y<1):
    0≤opticalGap B t y:=by
  have A:=T_strict.monotoneOn (rad_interior B (p.trans_lt y1)) (rad_interior B y1) (Euclidean.rad_mono B ht hy p)
  unfold opticalGap;linarith
theorem kernel_exact (q:ℂ) (B:Band) {t y:ℝ} (h:y<1):
    actualKernel q B t y=dampExponent q (opticalGap B t y):=by
  unfold actualKernel growC decayC dampExponent opticalGap
  rw [if_pos h,←Complex.exp_add];congr 1;push_cast;ring
theorem derivative_kernel_bound {q:ℂ} (h:0<q.re) (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y):
    ‖kernelDerivative q B t y‖≤1/q.re:=by
  by_cases e:y<1
  · unfold kernelDerivative;rw [if_pos (p.trans_lt e),if_pos e]
    exact damp_derivative_bound h (gap_nonneg B ht hy p e)
  · simp [kernelDerivative,e,h.le]
theorem kernel_uniform_remainder {q h:ℂ} (hq:0<q.re) (hh:‖h‖≤q.re/2) (B:Band)
    {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y):
    ‖actualKernel (q+h) B t y-actualKernel q B t y-h*kernelDerivative q B t y‖≤24*‖h‖^2/(q.re)^2:=by
  by_cases e:y<1
  · rw [kernel_exact _ B e,kernel_exact _ B e]
    unfold kernelDerivative;rw [if_pos (p.trans_lt e),if_pos e]
    exact uniform_damp_remainder hq hh (gap_nonneg B ht hy p e)
  · simp [actualKernel,decayC,kernelDerivative,e];positivity
theorem kernelDerivative_meas (q:ℂ) (B:Band) (t:ℝ):Measurable (kernelDerivative q B t):=by
  have Tm:Measurable T:=by unfold T;fun_prop
  have G:Measurable (opticalGap B t):=measurable_const.mul ((Tm.comp (rad_cont B).measurable).sub measurable_const)
  have V:Measurable (fun y:ℝ=>dampDerivative q (opticalGap B t y)):=by
    unfold dampDerivative dampExponent
    have C:=Complex.continuous_ofReal.measurable.comp G
    exact C.neg.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul C).neg)
  unfold kernelDerivative
  by_cases e:t<1
  · simp only [if_pos e]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) V measurable_const
  · simp [e] <;> exact measurable_const
def derivativeTail (q:ℂ) (B:Band) (U:S) (t:ℝ):ℂ:=∫ y in t..1,kernelDerivative q B t y*amp B U y
theorem derivativeTail_bound {q:ℂ} (h:0<q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖derivativeTail q B U t‖≤cap B U/q.re*(1-t):=by
  unfold derivativeTail
  have K:‖∫ y in t..1,kernelDerivative q B t y*amp B U y‖≤cap B U/q.re*|1-t|:=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy=>by
      rw [uIoc_of_le ht.2] at hy
      have p:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
      rw [norm_mul]
      calc _≤(1/q.re)*cap B U:=mul_le_mul (derivative_kernel_bound h B ht p hy.1.le) (amp_bound B U y) (norm_nonneg _) (one_div_nonneg.mpr h.le)
        _=_:=by ring)
  rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)] at K
theorem actualKernel_integral (q:ℂ) (B:Band) (U:S) (t:ℝ):
    growTailC q B U t=∫y in t..1,actualKernel q B t y*amp B U y:=by
  unfold growTailC tail;rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _;unfold actualKernel dAmpC;ring
theorem derivativeTail_remainder {q h:ℂ} (hq:0<q.re) (hh:‖h‖≤q.re/2) (B:Band) (U:S)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖growTailC (q+h) B U t-growTailC q B U t-h*derivativeTail q B U t‖≤
      24*‖h‖^2/(q.re)^2*cap B U*(1-t):=by
  have qh:0<(q+h).re:=by
    rw [Complex.add_re]
    have N:=Complex.abs_re_le_norm h
    have N':-‖h‖≤h.re:=by linarith [neg_abs_le h.re]
    linarith
  have J1:IntervalIntegrable (fun y=>actualKernel (q+h) B t y*amp B U y) volume t 1:=by
    unfold actualKernel
    simp_rw [mul_assoc]
    exact (bounded_interval (dAmpC_measurable _ B U) (dAmpC_bound qh B U) t 1).const_mul _
  have J2:IntervalIntegrable (fun y=>actualKernel q B t y*amp B U y) volume t 1:=by
    unfold actualKernel
    simp_rw [mul_assoc]
    exact (bounded_interval (dAmpC_measurable _ B U) (dAmpC_bound hq B U) t 1).const_mul _
  have J3:IntervalIntegrable (fun y=>kernelDerivative q B t y*amp B U y) volume t 1:=by
    have M:Measurable (fun y=>kernelDerivative q B t y*amp B U y):=(kernelDerivative_meas q B t).mul (amp_cont B U).measurable
    have N:IntegrableOn (fun _ :ℝ=>cap B U/q.re) (Ioc t 1):=integrableOn_const (measure_Ioc_lt_top.ne)
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
    apply N.mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y p
    have hy:y∈Icc (0:ℝ) 1:=⟨ht.1.trans p.1.le,p.2⟩
    rw [norm_mul]
    calc _≤(1/q.re)*cap B U:=mul_le_mul (derivative_kernel_bound hq B ht hy p.1.le) (amp_bound B U y) (norm_nonneg _) (one_div_nonneg.mpr hq.le)
      _=_:=by norm_num [div_eq_mul_inv];ring
  rw [actualKernel_integral,actualKernel_integral,derivativeTail,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub J1 J2,←intervalIntegral.integral_sub (J1.sub J2) (J3.const_mul h)]
  have P:‖∫y in t..1,(actualKernel (q+h) B t y*amp B U y-actualKernel q B t y*amp B U y)-h*(kernelDerivative q B t y*amp B U y)‖≤(24*‖h‖^2/(q.re)^2*cap B U)*|1-t|:=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy=>by
      rw [uIoc_of_le ht.2] at hy
      have p:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
      have e:(actualKernel (q+h) B t y*amp B U y-actualKernel q B t y*amp B U y)-h*(kernelDerivative q B t y*amp B U y)=
        (actualKernel (q+h) B t y-actualKernel q B t y-h*kernelDerivative q B t y)*amp B U y:=by ring
      rw [e,norm_mul];exact mul_le_mul (kernel_uniform_remainder hq hh B ht p hy.1.le) (amp_bound B U y) (norm_nonneg _) (by positivity))
  rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)] at P
#print axioms derivativeTail_remainder
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

