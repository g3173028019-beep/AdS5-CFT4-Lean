import AdS5CFT4.Localization.WilsonRotatingCharges
/-! First remove the true near-boundary energy cutoff, then
take the long rotating F1 limit. No cancellation of two
independently divergent charges is used. The actual regulated
J determines the long string cutoff scale. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

def tail(x:ℝ):ℝ:=exp (-2*x)

theorem tail_pos(x:ℝ):0<tail x:=by unfold tail;positivity
theorem tanh_tail(x:ℝ):tanh x=(1-tail x)/(1+tail x):=by
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg]
  unfold tail
  rw [show exp (-2*x)=(exp x)⁻¹^2 by rw [←exp_neg,pow_two,←exp_add];congr 1;ring]
  field_simp [(exp_pos x).ne',show 0<1+(exp x)⁻¹^2 by positivity]
  <;>ring
theorem ct_tail{x:ℝ}(X:0<x):ct x=(1+tail x)/(1-tail x):=by
  have T:tail x<1:=by unfold tail;apply exp_lt_one_iff.mpr;linarith
  have P:0<sinh x:=sinh_pos_iff.mpr X
  unfold ct
  rw [cosh_eq,sinh_eq,exp_neg]
  have E:exp (-2*x)=(exp x)⁻¹^2:=by rw [←exp_neg,pow_two,←exp_add];congr 1;ring
  have D:0<1-(exp x)⁻¹^2:=by unfold tail at T;rw [E] at T;exact sub_pos.mpr T
  have B:exp x-(exp x)⁻¹≠0:=by
    have H:=exp_lt_exp.mpr (show -x<x by linarith)
    rw [exp_neg] at H
    exact (sub_pos.mpr H).ne'
  rw [tail,E]
  field_simp [(exp_pos x).ne',D.ne',B]
  <;>ring

theorem tail_lim{k:ℝ}(K:0<k):Tendsto (fun R:ℝ=>tail (k*R)) atTop (𝓝 0):=by
  have E:Tendsto (fun R:ℝ=>2*k*R) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (show 0<2*k by positivity)).2 tendsto_id
  have H:=tendsto_exp_neg_atTop_nhds_zero.comp E
  apply H.congr'
  filter_upwards with R
  unfold tail
  change exp (-(2*k*R))=exp (-2*(k*R))
  congr 1;ring

theorem tanh_lim{k:ℝ}(K:0<k):Tendsto (fun R:ℝ=>tanh (k*R)) atTop (𝓝 1):=by
  simp_rw [tanh_tail]
  have H:=((tail_lim K).const_sub 1).div ((tail_lim K).const_add 1) (by norm_num:1+0≠(0:ℝ))
  change Tendsto (fun R:ℝ=>(1-tail (k*R))/(1+tail (k*R))) atTop (𝓝 ((1-(0:ℝ))/(1+0))) at H
  simpa using H

theorem ct_lim{k:ℝ}(K:0<k):Tendsto (fun R:ℝ=>ct (k*R)) atTop (𝓝 1):=by
  have H:=((tail_lim K).const_add 1).div ((tail_lim K).const_sub 1) (by norm_num:1-0≠(0:ℝ))
  change Tendsto (fun R:ℝ=>(1+tail (k*R))/(1-tail (k*R))) atTop (𝓝 ((1+(0:ℝ))/(1-0))) at H
  have J:Tendsto (fun R:ℝ=>(1+tail (k*R))/(1-tail (k*R))) atTop (𝓝 1):=by simpa using H
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R W
  exact (ct_tail (mul_pos K W)).symm

def renGap(k lam R:ℝ):ℝ:=pref lam*(tanh (k*R)-ct (k*R))
theorem remove_boundary{k R:ℝ}(K:0<k)(W:0<R)(lam:ℝ):
    Tendsto (fun ε=>subtractedE k lam ε R-chargeJ k lam R) (𝓝[>]0)
      (𝓝 (renGap k lam R)):=by
  have H:Tendsto (fun ε:ℝ=>pref lam*(tanh (k*R)-ct (k*R)-k*ε))
      (𝓝[>]0) (𝓝 (renGap k lam R)):=by
    unfold renGap
    simpa using ((((continuous_id.continuousAt (x:=(0:ℝ))).tendsto.const_mul k).const_sub
      (tanh (k*R)-ct (k*R))).const_mul (pref lam)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply H.congr'
  have A:∀ᶠ ε in 𝓝 (0:ℝ),ε∈Iio R:=Iio_mem_nhds W
  have Q:∀ᶠ ε in 𝓝[>] (0:ℝ),ε∈Iio R:=A.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,Q] with ε E B
  change 0<ε at E
  change ε<R at B
  exact (actual_counterterm K E B.le lam).symm

theorem long_gap{k:ℝ}(K:0<k)(lam:ℝ):Tendsto (renGap k lam) atTop (𝓝 0):=by
  unfold renGap
  simpa using (((tanh_lim K).sub (ct_lim K)).const_mul (pref lam))

theorem actual_length_relation{k lam:ℝ}(K:0<k)(L:0<lam)(R:ℝ):
    k*R-chargeJ k lam R/pref lam=tanh (k*R):=by
  rw [physical_J]
  have P:pref lam≠0:=by unfold pref;positivity
  field_simp [P]
  <;>ring

theorem asymptotic_length_shift{k lam:ℝ}(K:0<k)(L:0<lam):
    Tendsto (fun R=>k*R-chargeJ k lam R/pref lam) atTop (𝓝 1):=by
  simp_rw [actual_length_relation K L]
  exact tanh_lim K

#print axioms remove_boundary
#print axioms long_gap
#print axioms asymptotic_length_shift
end AdS5CFT4.Localization.WilsonRotating
