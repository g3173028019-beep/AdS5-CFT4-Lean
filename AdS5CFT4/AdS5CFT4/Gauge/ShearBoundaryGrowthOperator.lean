import AdS5CFT4.Gauge.ShearBoundaryKernelIntegral
import AdS5CFT4.Gauge.ShearComplexHorizonOperator
/-! Actual bounded closed-half-plane Jost growth operator. Its
boundary value is not defined as zero outside the open half-plane;
the true oscillatory integral is retained at Re q=0. Uniform
operator norm continuity follows from the physical DCT bound. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S)
open scoped Topology
theorem closedGrowth_bound {q:ℂ} (hq:0≤q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖growTailC q B U t‖≤cap B U*(1-t):=by
  rw [actualKernel_integral]
  have K:‖∫ y in t..1,actualKernel q B t y*amp B U y‖≤cap B U*|1-t|:=intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy=>by
      rw [uIoc_of_le ht.2] at hy
      have p:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (closed_kernel_bound hq B ht p hy.1.le)).trans (amp_bound B U y))
  rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)] at K
theorem closedGrowth_cont {q:ℂ} (hq:0≤q.re) (B:Band) (U:S):
    ContinuousOn (growTailC q B U) (Icc (0:ℝ) 1):=by
  have C:=tail_cont (dAmpC_measurable q B U) (dAmp_closed_bound hq B U)
  intro t ht;rcases ht.2.eq_or_lt with e|e
  · subst t
    have z:growTailC q B U 1=0:=by simp [growTailC,tail_end]
    change Tendsto (growTailC q B U) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (growTailC q B U 1))
    rw [z];apply tendsto_iff_norm_sub_tendsto_zero.mpr;simp only [sub_zero]
    have D:ContinuousAt (fun t:ℝ=>cap B U*(1-t)) 1:=continuous_const.continuousAt.mul (continuous_const.continuousAt.sub continuous_id.continuousAt)
    have K:Tendsto (fun t:ℝ=>cap B U*(1-t)) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0):=by
      simpa using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Icc (0:ℝ) 1))
    apply squeeze_zero' _ _ K
    · exact Eventually.of_forall fun _=>norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with x hx;exact closedGrowth_bound hq B U hx
  · exact (growC_contAt e q B).continuousWithinAt.mul (C t ht)
theorem closedGrowth_add {q:ℂ} (hq:0≤q.re) (B:Band) (U V:S) (t:ℝ):
    growTailC q B (U+V) t=growTailC q B U t+growTailC q B V t:=by
  unfold growTailC tail dAmpC
  simp_rw [amp_add,mul_add]
  have A:=bounded_interval (dAmpC_measurable q B U) (dAmp_closed_bound hq B U) t 1
  have D:=bounded_interval (dAmpC_measurable q B V) (dAmp_closed_bound hq B V) t 1
  exact congrArg (fun w=>growC q B t*w) (intervalIntegral.integral_add A D) |>.trans (by simp only [dAmpC];ring)
def closedGrowthMap (q:ℂ) (p:0≤q.re) (B:Band) (U:S):S:=
  ⟨fun t=>growTailC q B U t,continuousOn_iff_continuous_restrict.mp (closedGrowth_cont p B U)⟩
def closedGrowthLinear (q:ℂ) (p:0≤q.re) (B:Band):S→ₗ[ℂ] S where
  toFun U:=closedGrowthMap q p B U
  map_add' U V:=by ext t;exact closedGrowth_add p B U V t
  map_smul' c U:=by
    ext t
    change growTailC q B (c•U) t=c*growTailC q B U t
    have A:(fun y=>dAmpC q B (c•U) y)=fun y=>c*dAmpC q B U y:=by
      funext y;unfold dAmpC;rw [amp_smul];ring
    unfold growTailC tail;rw [A,intervalIntegral.integral_const_mul];ring
def closedGrowthCLM (q:ℂ) (p:0≤q.re) (B:Band):Hop:=
  (closedGrowthLinear q p B).mkContinuous (24*width B) (fun U=>by
    apply (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr
    intro t
    exact (closedGrowth_bound p B U t.property).trans
      (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [t.property.1])))
def closedGrowthOp (B:Band) (q:ℂ):Hop:=if h:0≤q.re then closedGrowthCLM q h B else 0
theorem closedGrowth_open {q:ℂ} (h:0<q.re) (B:Band):closedGrowthOp B q=growOperator B q:=by
  unfold closedGrowthOp growOperator;rw [dif_pos h.le,dif_pos h]
  ext U t;rfl
theorem closedGrowth_norm {q:ℂ} (h:0≤q.re) (B:Band):‖closedGrowthOp B q‖≤24*width B:=by
  unfold closedGrowthOp;rw [dif_pos h]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [(width_pos B).le])
  intro U;exact (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr (fun t=>
    (closedGrowth_bound h B U t.property).trans (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [t.property.1])))
theorem edgeGrowth_operator_norm {q z:ℂ} (hq:0≤q.re) (hz:0≤z.re) (B:Band):
    ‖closedGrowthOp B q-closedGrowthOp B z‖≤24*width B*edgeIntegral B q z:=by
  unfold closedGrowthOp;rw [dif_pos hq,dif_pos hz]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity [(width_pos B).le]) (edgeIntegral_nonneg B q z))
  intro U
  have e:(24*width B*edgeIntegral B q z)*‖U‖=cap B U*edgeIntegral B q z:=by unfold cap;ring
  rw [e]
  apply (ContinuousMap.norm_le _ (mul_nonneg (cap_nonneg B U) (edgeIntegral_nonneg B q z))).mpr
  intro t
  exact edge_growth_bound hq hz B U t.property
theorem closedGrowth_norm_cont {z:ℂ} (hz:0≤z.re) (B:Band):
    Tendsto (fun q=>‖closedGrowthOp B q-closedGrowthOp B z‖) (𝓝[{q:ℂ|0≤q.re}] z) (𝓝 0):=by
  have D:=((edgeIntegral_zero_limit B z).const_mul (24*width B)).mono_left (nhdsWithin_le_nhds (s:={q:ℂ|0≤q.re}))
  rw [mul_zero] at D
  apply squeeze_zero' _ _ D
  · exact Eventually.of_forall fun _=>ContinuousLinearMap.opNorm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with q hq;exact edgeGrowth_operator_norm hq hz B
#print axioms closedGrowth_open
#print axioms closedGrowth_norm_cont
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

