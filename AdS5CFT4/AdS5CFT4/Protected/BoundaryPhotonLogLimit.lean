import AdS5CFT4.Protected.BoundaryPhotonLogSplit

/-! The finite K₀ UV part is not assumed: use the exact
reciprocal/log split and dominated convergence in all three
remaining absolutely integrable terms. Define c by the genuine
finite integrals (c = −Euler γ in conventional special functions).
Only c as finite number is needed for the local renormalization
scheme; no separate numerical Euler-constant identification. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology

def finiteC:ℝ:=(∫s,reg s ∂unitRay)+(∫s,tail s ∂farRay)
lemma reg_limit:Tendsto (fun a:ℝ=>∫s,regW a s ∂unitRay) (𝓝[>] (0:ℝ)) (𝓝 (∫s,reg s ∂unitRay)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=>1)
  · exact Eventually.of_forall fun a=>(regW_meas a).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
    exact regW_bound ha.le hs.1
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
    have H:Continuous (fun a:ℝ=>regW a s):=by unfold regW;fun_prop
    rw [←regW_zero]
    exact H.continuousAt.continuousWithinAt.tendsto
lemma tail_limit:Tendsto (fun a:ℝ=>∫s,tailW a s ∂farRay) (𝓝[>] (0:ℝ)) (𝓝 (∫s,tail s ∂farRay)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun s:ℝ=>exp (-s))
  · exact Eventually.of_forall fun a=>(tailW_meas a).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    exact tailW_bound ha.le hs
  · exact integrableOn_exp_neg_Ioi 1
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    have H:Continuous (fun a:ℝ=>tailW a s):=by unfold tailW;fun_prop
    rw [←tailW_zero]
    exact H.continuousAt.continuousWithinAt.tendsto
lemma cut_reg_read(a:ℝ)(ha:0<a):
    (∫s in Ioo a 1,reg s)=∫s,(Ioi a).indicator reg s ∂unitRay:=by
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have G:Ioi a ∩ Ioo 0 1=Ioo a 1:=by
    ext s;simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · exact fun H=>⟨H.1,H.2.2⟩
    · exact fun H=>⟨H.1,lt_trans ha H.1,H.2⟩
  rw [G]
lemma cut_reg_limit:Tendsto (fun a:ℝ=>∫s in Ioo a 1,reg s) (𝓝[>] (0:ℝ)) (𝓝 (∫s,reg s ∂unitRay)):=by
  have M:Measurable reg:=by unfold reg;fun_prop
  have H:Tendsto (fun a:ℝ=>∫s,(Ioi a).indicator reg s ∂unitRay) (𝓝[>] (0:ℝ)) (𝓝 (∫s,reg s ∂unitRay)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=>1)
    · exact Eventually.of_forall fun a=>(M.indicator measurableSet_Ioi).aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
        by_cases h:s∈Ioi a
        · rw [indicator_of_mem h];exact reg_bound hs.1
        · rw [indicator_of_notMem h,norm_zero];norm_num
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds hs.1).filter_mono nhdsWithin_le_nhds] with a ha
      rw [indicator_of_mem (show s∈Ioi a from ha)]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha using (cut_reg_read a ha).symm

theorem actual_K0_log_finite:Tendsto (fun a:ℝ=>moment 1 a+log a) (𝓝[>] (0:ℝ)) (𝓝 (2*finiteC)):=by
  have H:=((reg_limit.add tail_limit).add cut_reg_limit).add (tendsto_const_nhds (x:=(∫s,tail s ∂farRay)))
  have J:Tendsto (fun a:ℝ=>(∫s,regW a s ∂unitRay)+(∫s,tailW a s ∂farRay)+(∫s in Ioo a 1,reg s)+(∫s,tail s ∂farRay))
      (𝓝[>] (0:ℝ)) (𝓝 (2*finiteC)):=by
    convert H using 1
    unfold finiteC;ring
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha h1
  exact (actual_log_split a ha h1).symm
#print axioms actual_K0_log_finite
end AdS5CFT4.Protected.BoundaryPhoton
