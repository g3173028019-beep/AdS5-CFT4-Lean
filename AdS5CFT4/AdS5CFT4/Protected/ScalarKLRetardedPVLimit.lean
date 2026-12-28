import AdS5CFT4.Protected.ScalarKLRetardedPVReal

/-! Actual finite principal-value real part at strictly positive
timelike s. Local subtraction at the pole and outer UV
subtraction are logically different: the former does not
modify the retarded absorptive part or the subtraction scheme.
The resulting absolute integral is a specific finite PV readout. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter MeasureTheory
open scoped Topology
lemma pv_point_limit(n:ℕ)(d M s μ:ℝ)(hμ:μ≠s):
    Tendsto (fun e:ℝ=>pvRemainder n d M s e μ) (𝓝[>] 0) (𝓝 (pvCore n d M s μ)):=by
  have C:ContinuousAt (fun e:ℝ=>realKernel e (μ-s)) 0:=by
    unfold realKernel
    exact continuousAt_const.div (continuousAt_const.add ((continuousAt_id (x:=0)).pow 2))
      (by change (μ-s)^2+(0:ℝ)^2≠0;rw [zero_pow (by decide:2≠0),add_zero];exact pow_ne_zero _ (sub_ne_zero.mpr hμ))
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:realKernel 0 (μ-s)=(μ-s)⁻¹:=by
    unfold realKernel
    norm_num
    field_simp [sub_ne_zero.mpr hμ]
  simpa [pvRemainder,pvCore,E,div_eq_mul_inv] using H.const_mul (poleSubtract n d M s μ)
lemma pvCore_meas(n:ℕ)(d M s:ℝ):Measurable (pvCore n d M s):=by
  unfold pvCore poleSubtract poleConstant
  exact ((weight_meas n d M).sub (measurable_const.indicator measurableSet_Ioo)).div (by fun_prop)
lemma pvRemainder_meas(n:ℕ)(d M s e:ℝ):Measurable (pvRemainder n d M s e):=by
  unfold pvRemainder poleSubtract poleConstant
  exact ((weight_meas n d M).sub (measurable_const.indicator measurableSet_Ioo)).mul (by unfold realKernel;fun_prop)
lemma pvRemainder_L1(n:ℕ)(d M s C e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(hC:0≤C)(he:0<e)
    (HL:∀x∈poleWindow s,‖spectralWeight n d M x-spectralWeight n d M s‖≤C*‖x-s‖):
    Integrable (pvRemainder n d M s e) posMeasure:=by
  apply (pvDominant_L1 n d M s C hd hn hM).mono' (pvRemainder_meas n d M s e).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
  exact pv_bound n d M s C e μ hd hM hs hC he hμ HL
lemma pvCore_L1(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Integrable (pvCore n d M s) posMeasure:=by
  obtain ⟨C,hC,HL⟩:=true_weight_lipschitz n d M s hM hs
  apply (pvDominant_L1 n d M s C hd hn hM).mono' (pvCore_meas n d M s).aestronglyMeasurable
  have N:∀ᵐ μ:ℝ ∂posMeasure,μ≠s:=by rw [ae_iff];simp [posMeasure]
  filter_upwards [N,ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ hμ0
  apply le_of_tendsto (pv_point_limit n d M s μ hμ).norm
  filter_upwards [self_mem_nhdsWithin] with e he
  exact pv_bound n d M s C e μ hd hM hs hC he hμ0 HL
lemma pv_integral_limit(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>∫μ,pvRemainder n d M s e μ ∂posMeasure) (𝓝[>] 0)
      (𝓝 (∫μ,pvCore n d M s μ ∂posMeasure)):=by
  obtain ⟨C,hC,HL⟩:=true_weight_lipschitz n d M s hM hs
  refine tendsto_integral_filter_of_dominated_convergence (pvDominant n d M s C)
    (Eventually.of_forall fun e=>(pvRemainder_meas n d M s e).aestronglyMeasurable)
    ?_ (pvDominant_L1 n d M s C hd hn hM) ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
    exact pv_bound n d M s C e μ hd hM hs hC he hμ HL
  · have N:∀ᵐ μ:ℝ ∂posMeasure,μ≠s:=by rw [ae_iff];simp [posMeasure]
    filter_upwards [N] with μ hμ using pv_point_limit n d M s μ hμ
lemma core_real_eq_pv(n:ℕ)(d M s e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(he:0<e):
    (coreTransform n d M s e).re=∫μ,pvRemainder n d M s e μ ∂posMeasure:=by
  obtain ⟨C,hC,HL⟩:=true_weight_lipschitz n d M s hM hs
  have I:=pvRemainder_L1 n d M s C e hd hn hM hs hC he HL
  have A:=Complex.reCLM.integral_comp_comm (core_L1 n d M s e hd hn hM hs he)
  change (∫μ,(coreCauchy n d M s e μ).re ∂posMeasure)=(coreTransform n d M s e).re at A
  rw [←A]
  simp_rw [cauchy_real_point]
  have D:Integrable (fun μ=>spectralWeight n d M μ*realKernel e (μ-s)) posMeasure:=by
    have H:=Complex.reCLM.integrable_comp (core_L1 n d M s e hd hn hM hs he)
    change Integrable (fun μ=>(coreCauchy n d M s e μ).re) posMeasure at H
    simpa only [cauchy_real_point] using H
  have E:Integrable (fun μ=>poleConstant n d M s μ*realKernel e (μ-s)) posMeasure:=by
    apply (D.sub I).congr
    filter_upwards with μ
    simp only [Pi.sub_apply,pvRemainder,poleSubtract]
    ring
  have J(μ:ℝ):spectralWeight n d M μ*realKernel e (μ-s)=
      pvRemainder n d M s e μ+poleConstant n d M s μ*realKernel e (μ-s):=by
    unfold pvRemainder poleSubtract;ring
  simp_rw [J]
  rw [integral_add I E,symmetric_real_zero n d M s e hs he,add_zero]
theorem actual_core_real_PV(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>(coreTransform n d M s e).re) (𝓝[>] 0)
      (𝓝 (∫μ,pvCore n d M s μ ∂posMeasure)):=by
  apply (pv_integral_limit n d M s hd hn hM hs).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (core_real_eq_pv n d M s e hd hn hM hs he).symm
/-- Both real and imaginary components of the actual timelike
boundary value now have a genuine finite limit. The PV piece is
written as the explicit pole-subtracted absolutely integrable
ray integral, not as a formal divergent original integral. -/
theorem actual_core_full_boundary(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (coreTransform n d M s) (𝓝[>] 0)
      (𝓝 (((∫μ,pvCore n d M s μ ∂posMeasure):ℝ)+Complex.I*(π*spectralWeight n d M s:ℝ))) :=by
  have R:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_core_real_PV n d M s hd hn hM hs)
  have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp (core_im_limit n d M s hd hn hM hs)
  have H:=R.add (J.const_mul Complex.I)
  apply H.congr'
  filter_upwards with e
  simpa [mul_comm] using Complex.re_add_im (coreTransform n d M s e)
#print axioms pvCore_L1
#print axioms actual_core_real_PV
#print axioms actual_core_full_boundary
end AdS5CFT4.Protected.ScalarKL

namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter MeasureTheory
open scoped Topology
theorem actual_retarded_full_boundary(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (retardedTransform n d M s) (𝓝[>] 0)
      (𝓝 (((M+s:ℝ):ℂ)^n*((∫μ,pvCore n d M s μ ∂posMeasure:ℝ)+
        Complex.I*(π*spectralWeight n d M s:ℝ)))):=by
  have C:Continuous (prefactor n M s):=by unfold prefactor;fun_prop
  have A:=C.continuousAt (x:=0) |>.tendsto |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have H:=A.mul (actual_core_full_boundary n d M s hd hn hM hs)
  simp_rw [←retarded_factor] at H
  simpa only [prefactor,Complex.ofReal_zero,mul_zero,add_zero] using H
#print axioms actual_retarded_full_boundary
end AdS5CFT4.Protected.ScalarKL
