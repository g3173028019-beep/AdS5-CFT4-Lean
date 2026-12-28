import AdS5CFT4.Protected.ScalarKLRetardedSubtracted

/-! Off the timelike cut the same original subtracted integral
converges to the Euclidean value, not merely to a real formal
analytic continuation. The spacelike sign and positive
subtraction point give a uniform Beta-integrable majorant. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter MeasureTheory
open scoped Topology

lemma spacelike_core_bound(n:ℕ)(d M P e μ:ℝ)(hd:1<d)(hM:0<M)(hP:0<P)(hμ:0<μ):
    ‖coreCauchy n d M (-P) e μ‖≤(1+M/P)*spectralBase n d M μ:=by
  have A:μ+P≤‖retDen (-P) e μ‖:=by
    have J:=Complex.abs_re_le_norm (retDen (-P) e μ)
    rw [den_re,sub_neg_eq_add,abs_of_pos (by positivity:0<μ+P)] at J
    exact J
  have H:0<‖retDen (-P) e μ‖:=(by positivity:0<μ+P).trans_le A
  have J:μ+M≤(1+M/P)*‖retDen (-P) e μ‖:=by
    have E:M≤(M/P)*‖retDen (-P) e μ‖:=by
      have Q:=mul_le_mul_of_nonneg_left A (show 0≤M/P by positivity)
      have T: M≤M/P*(μ+P):=by
        rw [mul_add,div_mul_cancel₀ M hP.ne']
        linarith [show 0≤M/P*μ by positivity]
      exact T.trans Q
    linarith
  rw [coreCauchy,norm_div,Complex.norm_real,Real.norm_of_nonneg (weight_pos n d M μ hd hM hμ).le,
    weight_base n d M μ hM hμ,mul_div_assoc]
  calc _≤spectralBase n d M μ*(1+M/P):=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ H).2 J) (base_pos n d M μ hd hM hμ).le
       _=_:=mul_comm _ _
theorem spacelike_core_limit(n:ℕ)(d M P:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hP:0<P):
    Tendsto (coreTransform n d M (-P)) (𝓝 0) (𝓝 (coreTransform n d M (-P) 0)):=by
  unfold coreTransform
  apply tendsto_integral_filter_of_dominated_convergence (fun μ=>(1+M/P)*spectralBase n d M μ)
  · exact Eventually.of_forall fun e=>(core_meas n d M (-P) e).aestronglyMeasurable
  · exact Eventually.of_forall fun e=>by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
      exact spacelike_core_bound n d M P e μ hd hM hP hμ
  · exact (base_L1 n d M hd hn hM).const_mul _
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
    have H0:0<μ:=hμ
    have C:ContinuousAt (fun e:ℝ=>retDen (-P) e μ) 0:=by unfold retDen;fun_prop
    have D:retDen (-P) 0 μ≠0:=by
      have E:((μ+P:ℝ):ℂ)≠0:=by exact_mod_cast (show 0<μ+P by positivity).ne'
      simpa [retDen] using E
    exact (continuousAt_const.div C D).tendsto
theorem spacelike_retarded_limit(n:ℕ)(d M P:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hP:0<P):
    Tendsto (retardedTransform n d M (-P)) (𝓝 0)
      (𝓝 ((∫μ,subtracted n d P M μ ∂posMeasure):ℂ)):=by
  have C:Continuous (prefactor n M (-P)):=by unfold prefactor;fun_prop
  have H:=C.continuousAt (x:=0) |>.tendsto |>.mul (spacelike_core_limit n d M P hd hn hM hP)
  simp_rw [←retarded_factor] at H
  have E:retPole (-P) 0=(P:ℂ):=by simp [retPole]
  have J:retardedTransform n d M (-P) 0=((∫μ,subtracted n d P M μ ∂posMeasure):ℂ):=by
    rw [retardedTransform,E]
    simp_rw [euclidean_literal]
  rwa [J] at H
theorem spacelike_no_cut(n:ℕ)(d M P:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hP:0<P):
    Tendsto (fun e:ℝ=>(retardedTransform n d M (-P) e).im) (𝓝 0) (𝓝 0):=by
  have H:=Complex.continuous_im.continuousAt.tendsto.comp (spacelike_retarded_limit n d M P hd hn hM hP)
  rwa [integral_complex_ofReal,Complex.ofReal_im] at H
#print axioms spacelike_core_limit
#print axioms spacelike_retarded_limit
#print axioms spacelike_no_cut
end AdS5CFT4.Protected.ScalarKL
