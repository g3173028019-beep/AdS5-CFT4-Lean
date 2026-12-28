import AdS5CFT4.Gauge.ShearBoundaryKernelContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Uniform variation of actual Jost tail integrals as the complex
retarded frequency approaches the imaginary q-axis. The finite
dominating function does not truncate the optical coordinate. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S)
open scoped Topology
def edgeBound (B:Band) (q z:ℂ) (y:ℝ):ℝ:=min 2 (2*|T (rad B y)| * ‖q-z‖)
def edgeIntegral (B:Band) (q z:ℂ):ℝ:=∫y in (0:ℝ)..1,edgeBound B q z y
theorem edgeBound_meas (B:Band) (q z:ℂ):Measurable (edgeBound B q z):=by
  have Tm:Measurable T:=by unfold T;fun_prop
  unfold edgeBound
  exact measurable_const.min ((measurable_const.mul (continuous_abs.measurable.comp (Tm.comp (rad_cont B).measurable))).mul measurable_const)
theorem edgeBound_nonneg (B:Band) (q z:ℂ) (y:ℝ):0≤edgeBound B q z y:=by unfold edgeBound;positivity
theorem edgeBound_le (B:Band) (q z:ℂ) (y:ℝ):edgeBound B q z y≤2:=min_le_left _ _
theorem edgeBound_integrable (B:Band) (q z:ℂ) (a b:ℝ):IntervalIntegrable (edgeBound B q z) volume a b:=by
  have M:=integrableOn_const (C:=(2:ℝ)) (μ:=volume) (s:=uIcc a b) (by unfold uIcc;exact measure_Icc_lt_top.ne)
  have I:IntegrableOn (edgeBound B q z) (uIcc a b) volume:=M.mono' (edgeBound_meas B q z).aestronglyMeasurable
    (Eventually.of_forall (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (edgeBound_nonneg B q z y)];exact edgeBound_le B q z y))
  exact I.intervalIntegrable
theorem edgeIntegral_nonneg (B:Band) (q z:ℂ):0≤edgeIntegral B q z:=by
  unfold edgeIntegral;exact intervalIntegral.integral_nonneg zero_le_one (fun y _=>edgeBound_nonneg B q z y)
theorem edgeIntegral_zero_limit (B:Band) (z:ℂ):Tendsto (fun q=>edgeIntegral B q z) (𝓝 z) (𝓝 0):=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have M:∀ᶠ q:ℂ in 𝓝 z,AEStronglyMeasurable (edgeBound B q z) μ:=Eventually.of_forall
    (fun q=>(edgeBound_meas B q z).aestronglyMeasurable)
  have Q:∀ᶠ q:ℂ in 𝓝 z,∀ᵐy ∂μ,‖edgeBound B q z y‖≤(2:ℝ):=Eventually.of_forall
    (fun q=>Eventually.of_forall (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (edgeBound_nonneg B q z y)];exact edgeBound_le B q z y))
  have I:Integrable (fun _:ℝ=>(2:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have P:∀ᵐy ∂μ,Tendsto (fun q=>edgeBound B q z y) (𝓝 z) (𝓝 (0:ℝ)):=by
    filter_upwards with y
    have C:Continuous (fun q:ℂ=>edgeBound B q z y):=by
      unfold edgeBound;exact continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const).norm)
    simpa [edgeBound] using (C.continuousAt (x:=z)).tendsto
  have E:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _=>2) M Q I P
  simp only [integral_zero] at E
  simpa only [edgeIntegral,intervalIntegral.integral_of_le zero_le_one,μ] using E
theorem dAmp_closed_bound {q:ℂ} (h:0≤q.re) (B:Band) (U:S) (t:ℝ):‖dAmpC q B U t‖≤cap B U:=by
  have A:‖decayC q B t‖≤1:=by
    unfold decayC
    by_cases e:t<1
    · rw [if_pos e,Complex.norm_exp]
      have v:=rad_interior B e
      have p:0≤T (rad B t):=v.1.le.trans (T_ge v)
      apply Real.exp_le_one_iff.mpr
      simp [Complex.mul_re]
      nlinarith [mul_nonneg h p]
    · simp [e]
  unfold dAmpC;rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) A).trans (amp_bound B U t)
theorem edge_growth_bound {q z:ℂ} (hq:0≤q.re) (hz:0≤z.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖growTailC q B U t-growTailC z B U t‖≤cap B U*edgeIntegral B q z:=by
  have J1:IntervalIntegrable (fun y=>actualKernel q B t y*amp B U y) volume t 1:=by
    unfold actualKernel;simp_rw [mul_assoc]
    exact (bounded_interval (dAmpC_measurable _ B U) (dAmp_closed_bound hq B U) t 1).const_mul _
  have J2:IntervalIntegrable (fun y=>actualKernel z B t y*amp B U y) volume t 1:=by
    unfold actualKernel;simp_rw [mul_assoc]
    exact (bounded_interval (dAmpC_measurable _ B U) (dAmp_closed_bound hz B U) t 1).const_mul _
  rw [actualKernel_integral,actualKernel_integral,←intervalIntegral.integral_sub J1 J2]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
  have i:IntervalIntegrable (fun y=>cap B U*edgeBound B q z y) volume t 1:=(edgeBound_integrable B q z t 1).const_mul _
  refine (intervalIntegral.integral_mono_on ht.2 (J1.sub J2).norm i (fun y p=>?_)).trans ?_
  · have hy:y∈Icc (0:ℝ) 1:=⟨ht.1.trans p.1,p.2⟩
    rw [←sub_mul,norm_mul,mul_comm]
    exact mul_le_mul (amp_bound B U y) (boundary_kernel_change hq hz B ht hy p.1) (norm_nonneg _) (cap_nonneg B U)
  · rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (cap_nonneg B U)
    exact intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
      (Eventually.of_forall (edgeBound_nonneg B q z)) (edgeBound_integrable B q z 0 1)
#print axioms edgeIntegral_zero_limit
#print axioms edge_growth_bound
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

