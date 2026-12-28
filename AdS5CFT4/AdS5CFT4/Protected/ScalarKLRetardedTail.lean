import AdS5CFT4.Protected.ScalarKLRetardedWeight

/-! The timelike cut of the original, potentially unbounded
spectral density. The actual UV-subtracted Beta-integrable
spectralBase dominates the tail uniformly with an explicit
vanishing O(ε) bound. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Filter
open scoped Topology

lemma poisson_global_bound(e s M μ:ℝ)(he:0<e)(hs:0<s)(hM:0<M):
    (μ+M)*poisson e (μ-s)≤1+(s+M)/e:=by
  let D:ℝ:=(μ-s)^2+e^2
  have hD:0<D:=by unfold D;positivity
  have A:μ+M≤|μ-s|+(s+M):=by linarith [le_abs_self (μ-s)]
  have H:e*|μ-s|≤D:=by
    unfold D
    nlinarith [sq_nonneg (e-|μ-s|),sq_abs (μ-s)]
  have J:e*(s+M)≤(s+M)/e*D:=by
    have T:e^2≤D:=by unfold D; nlinarith [sq_nonneg (μ-s)]
    have U:=mul_le_mul_of_nonneg_left T (show 0≤(s+M)/e by positivity)
    calc e*(s+M)=(s+M)/e*e^2:=by field_simp [he.ne'] <;> ring
         _≤_:=U
  unfold poisson
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hD).2
  calc (μ+M)*e≤e*|μ-s|+e*(s+M):=by linarith [mul_le_mul_of_nonneg_right A he.le]
       _≤D+(s+M)/e*D:=add_le_add H J
       _=_:=by ring
lemma off_window(s μ:ℝ)(hs:0<s)(H:μ∉poleWindow s):s/2≤|μ-s|:=by
  by_contra! E
  have J:=abs_lt.mp E
  exact H ⟨by linarith,by linarith⟩
def tailConstant(s M:ℝ):ℝ:=(s/2)⁻¹+(s+M)/(s/2)^2
lemma poisson_tail_bound(e s M μ:ℝ)(he:0<e)(hs:0<s)(hM:0<M)(H:μ∉poleWindow s):
    (μ+M)*poisson e (μ-s)≤e*tailConstant s M:=by
  let D:ℝ:=(μ-s)^2+e^2
  have hD:0<D:=by unfold D;positivity
  have hδ:0<s/2:=half_pos hs
  have A:=off_window s μ hs H
  have U:(s/2)*|μ-s|≤D:=by
    unfold D
    nlinarith [mul_nonneg (sub_nonneg.mpr A) (abs_nonneg (μ-s)),sq_abs (μ-s)]
  have V:(s/2)^2≤D:=by
    unfold D
    nlinarith [pow_le_pow_left₀ hδ.le A 2,sq_abs (μ-s)]
  have X:|μ-s|≤(s/2)⁻¹*D:=by
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hδ).2 (by simpa [mul_comm] using U)
  have Y:s+M≤(s+M)/(s/2)^2*D:=by
    have J:=mul_le_mul_of_nonneg_left V (show 0≤(s+M)/(s/2)^2 by positivity)
    calc _=(s+M)/(s/2)^2*(s/2)^2:=by field_simp [hδ.ne']
         _≤_:=J
  have Z:μ+M≤|μ-s|+(s+M):=by linarith [le_abs_self (μ-s)]
  unfold poisson
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hD).2
  unfold tailConstant
  nlinarith [mul_le_mul_of_nonneg_right Z he.le,mul_le_mul_of_nonneg_left X he.le,mul_le_mul_of_nonneg_left Y he.le]
def fullPoisson(n:ℕ)(d M s e μ:ℝ):ℝ:=spectralWeight n d M μ*poisson e (μ-s)
def localPoisson(n:ℕ)(d M s e μ:ℝ):ℝ:=localWeight n d M s μ*poisson e (μ-s)
def tailPoisson(n:ℕ)(d M s e μ:ℝ):ℝ:=fullPoisson n d M s e μ-localPoisson n d M s e μ
lemma full_bound(n:ℕ)(d M s e μ:ℝ)(hd:1<d)(hM:0<M)(hs:0<s)(he:0<e)(hμ:0<μ):
    0≤fullPoisson n d M s e μ∧fullPoisson n d M s e μ≤(1+(s+M)/e)*spectralBase n d M μ:=by
  refine ⟨mul_nonneg (weight_pos n d M μ hd hM hμ).le (poisson_nonneg e (μ-s) he),?_⟩
  rw [fullPoisson,weight_base n d M μ hM hμ,mul_assoc]
  calc _≤spectralBase n d M μ*(1+(s+M)/e):=
      mul_le_mul_of_nonneg_left (poisson_global_bound e s M μ he hs hM) (base_pos n d M μ hd hM hμ).le
       _=_:=mul_comm _ _
lemma tail_bound(n:ℕ)(d M s e μ:ℝ)(hd:1<d)(hM:0<M)(hs:0<s)(he:0<e)(hμ:0<μ):
    0≤tailPoisson n d M s e μ∧tailPoisson n d M s e μ≤e*tailConstant s M*spectralBase n d M μ:=by
  have B:=base_pos n d M μ hd hM hμ
  unfold tailPoisson localPoisson localWeight
  by_cases H:μ∈poleWindow s
  · rw [indicator_of_mem H]
    change 0≤fullPoisson n d M s e μ-fullPoisson n d M s e μ∧fullPoisson n d M s e μ-fullPoisson n d M s e μ≤_
    rw [sub_self]
    exact ⟨le_rfl,by unfold tailConstant;positivity⟩
  · rw [indicator_of_notMem H,zero_mul,sub_zero]
    refine ⟨(full_bound n d M s e μ hd hM hs he hμ).1,?_⟩
    rw [fullPoisson,weight_base n d M μ hM hμ,mul_assoc]
    calc _≤spectralBase n d M μ*(e*tailConstant s M):=
        mul_le_mul_of_nonneg_left (poisson_tail_bound e s M μ he hs hM H) B.le
         _=_:=mul_comm _ _
lemma full_L1(n:ℕ)(d M s e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(he:0<e):
    Integrable (fullPoisson n d M s e) posMeasure:=by
  apply ((base_L1 n d M hd hn hM).const_mul (1+(s+M)/e)).mono'
    (by apply Measurable.aestronglyMeasurable; exact (weight_meas n d M).mul (by unfold poisson;fun_prop))
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
  have B:=full_bound n d M s e μ hd hM hs he hμ
  rw [Real.norm_of_nonneg B.1];exact B.2
lemma tail_L1(n:ℕ)(d M s e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(he:0<e):
    Integrable (tailPoisson n d M s e) posMeasure:=by
  have H:Measurable (fun μ:ℝ=>poisson e (μ-s)):=by unfold poisson;fun_prop
  have J:Measurable (tailPoisson n d M s e):=((weight_meas n d M).mul H).sub ((local_meas n d M s).mul H)
  apply ((base_L1 n d M hd hn hM).const_mul (e*tailConstant s M)).mono' J.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
  have B:=tail_bound n d M s e μ hd hM hs he hμ
  rw [Real.norm_of_nonneg B.1];exact B.2
lemma tail_limit(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>∫μ,tailPoisson n d M s e μ ∂posMeasure) (𝓝[>] 0) (𝓝 0):=by
  apply squeeze_zero' ?_ ?_ (show Tendsto (fun e:ℝ=>e*(tailConstant s M*(∫μ,spectralBase n d M μ ∂posMeasure))) (𝓝[>] 0) (𝓝 0) by
    simpa using ((tendsto_id : Tendsto (fun e:ℝ=>e) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const _)
  · filter_upwards [self_mem_nhdsWithin] with e he
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
    exact (tail_bound n d M s e μ hd hM hs he hμ).1
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [←mul_assoc,←integral_const_mul]
    exact integral_mono_ae (tail_L1 n d M s e hd hn hM hs he) ((base_L1 n d M hd hn hM).const_mul _)
      (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
          exact (tail_bound n d M s e μ hd hM hs he hμ).2)
theorem actual_poisson_spectral_limit(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>∫μ,fullPoisson n d M s e μ ∂posMeasure)
      (𝓝[>] 0) (𝓝 (π*spectralWeight n d M s)):=by
  have H:=(local_poisson_limit n d M s hM hs).add (tail_limit n d M s hd hn hM hs)
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have I:Integrable (localPoisson n d M s e) posMeasure:=by
    have J:=(full_L1 n d M s e hd hn hM hs he).sub (tail_L1 n d M s e hd hn hM hs he)
    apply J.congr
    filter_upwards with μ
    simp only [Pi.sub_apply,tailPoisson]
    ring
  change (∫μ,localPoisson n d M s e μ ∂posMeasure)+(∫μ,tailPoisson n d M s e μ ∂posMeasure)=_
  rw [←integral_add I (tail_L1 n d M s e hd hn hM hs he)]
  apply integral_congr_ae
  filter_upwards with μ
  unfold tailPoisson
  ring
#print axioms poisson_tail_bound
#print axioms actual_poisson_spectral_limit
end AdS5CFT4.Protected.ScalarKL
