import AdS5CFT4.Protected.EinsteinShearExchange
/-! # Actual exchange strictness and UV/IR momentum boundary conditions
Zero boundary metric data, regular deep-interior momentum, and the integrated
Ward variation are checked on the Dirichlet Green inverse itself. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real MeasureTheory Set Filter Contact
open scoped Topology
private lemma ray_AE :∀ᵐ z:ℝ ∂rayMeasure,0<z:=ae_restrict_mem measurableSet_Ioi
private lemma tail_eq {J:ℝ→ℝ} {z:ℝ} (hz:0<z):
    tail J z=∫ r,(Ioi z).indicator J r ∂rayMeasure:=by
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hz.le)];rfl
theorem flux_ends {J:ℝ→ℝ} (h:Integrable J rayMeasure):
    Tendsto (tail J) (𝓝[>] 0) (𝓝 (∫ z,J z ∂rayMeasure)) ∧ Tendsto (tail J) atTop (𝓝 0):=by
  have hm (z:ℝ):AEStronglyMeasurable ((Ioi z).indicator J) rayMeasure:=
    h.aestronglyMeasurable.indicator measurableSet_Ioi
  have bound (z r:ℝ):‖(Ioi z).indicator J r‖≤‖J r‖:=by by_cases k:r∈Ioi z <;> simp [indicator,k]
  have duv:∀ᵐ r:ℝ ∂rayMeasure,Tendsto (fun z=>(Ioi z).indicator J r) (𝓝[>] 0) (𝓝 (J r)):=by
    filter_upwards [ray_AE] with r hr
    apply tendsto_const_nhds.congr';filter_upwards [(gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with z hz;simp [indicator,mem_Ioi,hz]
  have dir:∀ᵐ r:ℝ ∂rayMeasure,Tendsto (fun z=>(Ioi z).indicator J r) atTop (𝓝 (0:ℝ)):=by
    filter_upwards with r
    apply tendsto_const_nhds.congr';filter_upwards [eventually_ge_atTop r] with z hz;simp [indicator,mem_Ioi,not_lt_of_ge hz]
  have U:=tendsto_integral_filter_of_dominated_convergence (fun r=>‖J r‖) (.of_forall hm)
    (.of_forall (fun z=>ae_of_all _ (bound z))) h.norm duv
  have R:=tendsto_integral_filter_of_dominated_convergence (fun r=>‖J r‖) (.of_forall hm)
    (.of_forall (fun z=>ae_of_all _ (bound z))) h.norm dir
  constructor
  · apply U.congr';filter_upwards [self_mem_nhdsWithin] with z hz using (tail_eq hz).symm
  · simp only [integral_zero] at R
    apply R.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using (tail_eq hz).symm

theorem zero_dirichlet {J:ℝ→ℝ} (h:Integrable J rayMeasure):
    Tendsto (field J) (𝓝 (0:ℝ)) (𝓝 0):=by
  have H (z:ℝ):‖field J z‖≤z^4/4*(∫ r,‖J r‖ ∂rayMeasure):=by
    unfold field;rw [←integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (fieldL1 h z).norm (h.norm.const_mul _)
    filter_upwards with r;rw [norm_mul,Real.norm_of_nonneg (green_nonneg _ _)];exact mul_le_mul_of_nonneg_right (green_upper _ _) (norm_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have T:Tendsto (fun z:ℝ=>z^4/4*(∫ r,‖J r‖ ∂rayMeasure)) (𝓝 0) (𝓝 0):=by
    simpa using (((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).pow 4).div_const 4).mul_const (∫ r,‖J r‖ ∂rayMeasure)
  exact squeeze_zero (fun _=>norm_nonneg _) H T

private lemma positive_weight (f g:ℝ→ℝ) (F:Integrable f rayMeasure) (G:Integrable (fun r=>f r*g r) rayMeasure)
    (fn:0≤ᵐ[rayMeasure] f) (gn:∀ᵐ r ∂rayMeasure,0<g r) (m:0<∫ r,f r ∂rayMeasure):
    0<∫ r,f r*g r ∂rayMeasure:=by
  have N:0≤ᵐ[rayMeasure] fun r=>f r*g r:=fn.and gn |>.mono (fun r hr=>mul_nonneg hr.1 hr.2.le)
  apply (integral_nonneg_of_ae N).lt_of_ne'
  intro hz;have H:=(integral_eq_zero_iff_of_nonneg_ae N G).mp hz
  have hh:f=ᵐ[rayMeasure] 0:=by filter_upwards [H,gn] with r hr hg;exact (mul_eq_zero.mp hr).resolve_right hg.ne'
  exact m.ne' (by rw [integral_congr_ae hh];simp)

theorem strict_exchange {p q:ℝ} (hp:0<p) (hq:0<q):0<diagram p q:=by
  have mass {p:ℝ} (h:0<p):0<∫ z,shapeZ p z ∂rayMeasure:=by rw [(raw_moments h).1];positivity
  have N {p:ℝ} (h:0<p):0≤ᵐ[rayMeasure] shapeZ p:=ray_AE.mono (fun _ hz=>shapeZ_nonneg h hz)
  have P {z:ℝ} (hz:0<z):0<field (shapeZ q) z:=by
    have E (r:ℝ):green z r*shapeZ q r=shapeZ q r*green z r:=mul_comm _ _
    unfold field;simp_rw [E]
    apply positive_weight _ _ (shapeL1 hq).1 (by simpa only [E] using fieldL1 (shapeL1 hq).1 z) (N hq) (ray_AE.mono (fun _ hr=>green_pos hz hr)) (mass hq)
  have E (z:ℝ):(∫ r,innerDensity p q (z,r) ∂rayMeasure)=shapeZ p z*field (shapeZ q) z:=by
    unfold innerDensity field;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with r;ring
  unfold diagram;rw [integral_prod _ (diagramL1 hp hq)];simp_rw [E]
  have H:Integrable (fun z=>shapeZ p z*field (shapeZ q) z) rayMeasure:=by
    simpa only [E] using (diagramL1 hp hq).integral_prod_left
  exact positive_weight _ _ (shapeL1 hp).1 H (N hp) (ray_AE.mono (fun _ hz=>P hz)) (mass hp)
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.flux_ends
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.strict_exchange
