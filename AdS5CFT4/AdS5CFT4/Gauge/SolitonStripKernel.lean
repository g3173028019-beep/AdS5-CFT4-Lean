import AdS5CFT4.Gauge.SolitonStripMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Compact radial coordinate t=1−a/r. The cap variable b=a⁻⁴ is
restricted to [0,1]; two endpoints mean UV turn and cigar tip. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
def A(b t:ℝ):ℝ:=1-b*(1-t)^4
def B(b t:ℝ):ℝ:=1-b*(1-t)^4-(1-b)*(1-t)^6
def kernel(b t:ℝ):ℝ:=sqrt (1-b)*(1-t)^3/(sqrt (A b t)*sqrt (B b t))
def width(b:ℝ):ℝ:=2*sqrt (sqrt b)*(∫t in (0:ℝ)..1,kernel b t)
theorem gaps {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioc (0:ℝ) 1):
    0<A b t ∧ 0<B b t ∧ 1-b≤A b t ∧ t≤B b t :=by
  have U:0≤1-t:=sub_nonneg.mpr ht.2
  have V:1-t<1:=by linarith [ht.1]
  have P:(1-t)^4<1:=by simpa using pow_lt_pow_left₀ V U (by decide:4≠0)
  have R:0≤(1-t)^4:=by positivity
  have S:0≤1-b:=sub_nonneg.mpr hb.2
  have Z:A b t=(1-(1-t)^4)+(1-b)*(1-t)^4:=by unfold A;ring
  have W:B b t=(1-(1-t)^2)*(1+(1-t)^2+(1-b)*(1-t)^4):=by unfold B;ring
  have Q:t≤1-(1-t)^2:=by nlinarith [mul_nonneg ht.1.le U]
  have q:0≤(1-t)^2:=sq_nonneg _
  have r:t≤B b t:=by
    rw [W]
    calc
      t≤(1-(1-t)^2)*1:=by simpa using Q
      _≤_:=(mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg S R,q]) (by linarith [Q,ht.1.le]))
  refine ⟨?_,ht.1.trans_le r,?_,r⟩
  · rw [Z];nlinarith [mul_nonneg S R]
  · unfold A
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr P.le)]

theorem kernel_nonneg {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioc (0:ℝ) 1):0≤kernel b t:=by
  unfold kernel
  exact div_nonneg (mul_nonneg (sqrt_nonneg _) (pow_nonneg (sub_nonneg.mpr ht.2) 3))
     (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
theorem kernel_bound {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioc (0:ℝ) 1):kernel b t≤t^(-(1/2):ℝ):=by
  obtain ⟨a,d,hA,hB⟩:=gaps hb ht
  have Y:sqrt (1-b)≤sqrt (A b t):=sqrt_le_sqrt hA
  have Z:sqrt t≤sqrt (B b t):=sqrt_le_sqrt hB
  have U:(1-t)^3≤1:=by
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (show 1-t≤1 by linarith [ht.1]) 3
  rw [rpow_neg ht.1.le,←sqrt_eq_rpow]
  unfold kernel
  apply (div_le_iff₀ (by positivity : 0<sqrt (A b t)*sqrt (B b t))).2
  have M:sqrt (1-b)*(1-t)^3≤sqrt (A b t):=
    (mul_le_of_le_one_right (sqrt_nonneg _) U).trans Y
  calc
    _≤sqrt (A b t):=M
    _=(sqrt t)⁻¹*(sqrt (A b t)*sqrt t):=by field_simp [(sqrt_pos.mpr ht.1).ne']
    _≤_:=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Z (sqrt_nonneg _)) (by positivity))

theorem kernel_meas (b:ℝ):Measurable (kernel b):=by unfold kernel A B;fun_prop
theorem kernel_cont_at {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioc (0:ℝ) 1):
    ContinuousAt (fun b=>kernel b t) b:=by
  obtain ⟨a,d,_,_⟩:=gaps hb ht
  unfold kernel A B
  have ha:A b t>0:=a
  have hd:B b t>0:=d
  unfold A at ha;unfold B at hd
  fun_prop (disch:=positivity)

theorem majorant_integrable:IntervalIntegrable (fun t:ℝ=>t^(-(1/2):ℝ)) volume 0 1:=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem kernel_integrable {b:ℝ}(hb:b∈Icc (0:ℝ) 1):IntervalIntegrable (kernel b) volume 0 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp majorant_integrable).mono' (kernel_meas b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (kernel_nonneg hb ht)]
  exact kernel_bound hb ht

theorem width_continuous:ContinuousOn width (Icc (0:ℝ) 1):=by
  intro b hb
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have M:∀ᶠ q:ℝ in 𝓝[Icc (0:ℝ) 1] b,AEStronglyMeasurable (kernel q) μ:=
    Eventually.of_forall (fun q=>(kernel_meas q).aestronglyMeasurable)
  have D:∀ᶠ q:ℝ in 𝓝[Icc (0:ℝ) 1] b,∀ᵐt ∂μ,‖kernel q t‖≤t^(-(1/2):ℝ):=by
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (kernel_nonneg hq ht)]
    exact kernel_bound hq ht
  have I:Integrable (fun t:ℝ=>t^(-(1/2):ℝ)) μ:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp majorant_integrable
  have L:∀ᵐt ∂μ,Tendsto (fun q=>kernel q t) (𝓝[Icc (0:ℝ) 1] b) (𝓝 (kernel b t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (kernel_cont_at hb ht).tendsto.mono_left nhdsWithin_le_nhds
  have K:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) _ M D I L
  have C:Continuous (fun b:ℝ=>2*sqrt (sqrt b)):=by fun_prop
  have C':Tendsto (fun q:ℝ=>2*sqrt (sqrt q)) (𝓝[Icc (0:ℝ) 1] b) (𝓝 (2*sqrt (sqrt b))):=
    (C.continuousAt (x:=b)).tendsto.mono_left nhdsWithin_le_nhds
  unfold width ContinuousWithinAt
  simpa only [intervalIntegral.integral_of_le zero_le_one,μ] using C'.mul K
theorem width_endpoints:width 0=0 ∧ width 1=0:=by
  simp [width,kernel]
#print axioms kernel_bound
#print axioms kernel_integrable
#print axioms width_continuous
#print axioms width_endpoints
end AdS5CFT4.Gauge.SolitonStrip
