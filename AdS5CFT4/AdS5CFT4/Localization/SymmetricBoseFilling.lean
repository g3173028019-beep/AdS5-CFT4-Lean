import AdS5CFT4.Localization.SymmetricBoseEdge
/-! The continuum Bose saddle has one genuine solution below its finite
critical filling. This proof concerns the deterministic compact limiting
density; it is not a proof of canonical annealed saddle selection. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.SymmetricBose
def scaledFilling (u a:ℝ):ℝ:=∫x in Ioi 0,scaled u a x
theorem scaled_nonneg {u a x:ℝ}(U:0<u)(A:0≤a)(X:0<x):0≤ scaled u a x:=by
  unfold scaled;positivity [one_lt_exp_iff.mpr (show 0<x+a by linarith)]
theorem scaled_strict {u a b x:ℝ}(U:0<u)(A:0≤a)(AB:a<b)(X:0<x)(X4:x<4*u):
    scaled u b x<scaled u a x:=by
  have D:0<exp (x+a)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  have J:exp (x+a)-1<exp (x+b)-1:=sub_lt_sub_right (exp_lt_exp.mpr (by linarith)) _
  have K:0<sqrt (1-x/(4*u))*sqrt x:=by
    apply mul_pos _ (sqrt_pos.mpr X)
    apply sqrt_pos.mpr
    rw [sub_pos,div_lt_one (by positivity)];exact X4
  unfold scaled
  exact div_lt_div_of_pos_right (div_lt_div_of_pos_left K D J) pi_pos
theorem scaled_anti {u a b x:ℝ}(U:0<u)(A:0≤a)(AB:a≤b)(X:0<x):
    scaled u b x≤ scaled u a x:=by
  have D:0<exp (x+a)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  have J:exp (x+a)-1≤exp (x+b)-1:=sub_le_sub_right (exp_le_exp.mpr (by linarith)) _
  unfold scaled
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) D J) pi_pos.le
theorem scaledFilling_strict {u a b:ℝ}(U:0<u)(A:0≤a)(AB:a<b):
    scaledFilling u b<scaledFilling u a:=by
  let D:=fun x↦scaled u a x-scaled u b x
  have I:IntegrableOn D (Ioi 0):=(scaled_i U A).sub (scaled_i U (A.trans AB.le))
  have P:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] D:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact sub_nonneg.mpr (scaled_anti U A AB.le X)
  have Q:Ioo 0 (4*u)⊆Function.support D:=by
    intro x X
    exact (sub_pos.mpr (scaled_strict U A AB X.1 X.2)).ne'
  have H:0<volume.restrict (Ioi (0:ℝ)) (Function.support D):=by
    refine lt_of_lt_of_le ?_ (measure_mono Q)
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (show Ioo 0 (4*u)⊆Ioi 0 from fun _ X↦X.1),Real.volume_Ioo]
    simp [U]
  have E:0<∫x in Ioi 0,D x:=(integral_pos_iff_support_of_nonneg_ae P I).2 H
  unfold D at E
  rw [integral_sub (scaled_i U A) (scaled_i U (A.trans AB.le))] at E
  exact sub_pos.mp E
theorem scaledFilling_cont {u:ℝ}(U:0<u):ContinuousOn (scaledFilling u) (Ici 0):=by
  intro a A
  apply tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (F:=scaled u)
    (f:=scaled u a) (fun x↦period x/π)
  · exact Eventually.of_forall (fun b↦by apply Measurable.aestronglyMeasurable;unfold scaled;fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with b B
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact scaled_bound U B X
  · exact period_i.div_const π
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have H:ContinuousAt (fun b:ℝ↦scaled u b x) a:=by
      unfold scaled;fun_prop (disch:=exact (sub_pos.mpr (one_lt_exp_iff.mpr (show 0<x+a by linarith [A.out,X.out]))).ne')
    exact H.continuousWithinAt
theorem scaledFilling_zero {u:ℝ}(U:0<u):
    Tendsto (scaledFilling u) atTop (𝓝 0):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
    (F:=scaled u) (f:=fun _:ℝ↦(0:ℝ)) (fun x↦period x/π)
    (Eventually.of_forall (fun b↦by apply Measurable.aestronglyMeasurable;unfold scaled;fun_prop))
    ?_ (period_i.div_const π) ?_
  · simp only [integral_zero] at H;exact H
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with b B
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact scaled_bound U B X
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have E:Tendsto (fun b:ℝ↦exp (x+b)-1) atTop atTop:=by
      simpa [sub_eq_add_neg,Function.comp_def] using tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left atTop x tendsto_id))
    have R:=tendsto_inv_atTop_zero.comp E
    simpa [scaled,Function.comp_def,div_eq_mul_inv,mul_assoc] using ((R.const_mul (sqrt (1-x/(4*u))*sqrt x)).div_const π)
theorem filling_strict {u a b:ℝ}(U:0<u)(A:0≤a)(AB:a<b):filling u b<filling u a:=by
  have H:=scaledFilling_strict U A AB
  unfold scaledFilling at H
  rw [←dilation U b,←dilation U a] at H
  exact lt_of_mul_lt_mul_left H (by positivity)
theorem filling_cont {u:ℝ}(U:0<u):ContinuousOn (filling u) (Ici 0):=by
  have H:∀a,filling u a=scaledFilling u a/(u*sqrt u):=by
    intro a;apply (eq_div_iff (by positivity: u*sqrt u≠0)).mpr
    unfold scaledFilling;rw [mul_comm,dilation U]
  rw [show filling u=fun a↦scaledFilling u a/(u*sqrt u) from funext H]
  exact (scaledFilling_cont U).div_const _
theorem filling_zero {u:ℝ}(U:0<u):Tendsto (filling u) atTop (𝓝 0):=by
  have H:∀a,filling u a=scaledFilling u a/(u*sqrt u):=by
    intro a;apply (eq_div_iff (by positivity:u*sqrt u≠0)).mpr;unfold scaledFilling;rw [mul_comm,dilation U]
  rw [show filling u=fun a↦scaledFilling u a/(u*sqrt u) from funext H]
  simpa using (scaledFilling_zero U).div_const (u*sqrt u)
theorem unique_subcritical {u v:ℝ}(U:0<u)(V:0<v)(C:v<filling u 0):
    ∃!a:ℝ,0<a∧filling u a=v:=by
  obtain ⟨b,B,HB⟩:∃b:ℝ,0<b∧filling u b<v:=by
    have H:∀ᶠ b:ℝ in atTop,filling u b<v:=(filling_zero U).eventually (gt_mem_nhds V)
    obtain ⟨b,Hb,Kb⟩:=((eventually_gt_atTop (0:ℝ)).and H).exists
    exact ⟨b,Hb,Kb⟩
  have F:ContinuousOn (filling u) (Icc 0 b):=(filling_cont U).mono (fun a A↦A.1)
  obtain ⟨a,A,HA⟩:=intermediate_value_Icc' B.le F (show v∈Icc (filling u b) (filling u 0) from ⟨HB.le,C.le⟩)
  have A0:0<a:=lt_of_le_of_ne A.1 (by intro h;rw [←h] at HA;linarith)
  refine ⟨a,⟨A0,HA⟩,?_⟩
  intro c HC
  rcases lt_trichotomy c a with L|L|L
  · have H:=filling_strict U HC.1.le L;linarith [HC.2,HA]
  · exact L
  · have H:=filling_strict U A0.le L;linarith [HC.2,HA]
#print axioms unique_subcritical
end AdS5CFT4.Localization.SymmetricBose
