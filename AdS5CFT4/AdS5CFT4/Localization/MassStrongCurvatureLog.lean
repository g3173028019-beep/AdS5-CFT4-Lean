import AdS5CFT4.Localization.MassStrongCurvatureSlope
/-! Exact log-relative Barnes curvature at large scale, and the
strong fourth derivative. The logarithm is an actual integrated
derivative along a finite logarithmic scale path, with a uniform
log-gap bound valid before taking the limit. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MassStrongCurvature
open MassKernel MassCurvature MassLaplacianKernel MovingBarnes

def scaledPath(s g u:ℝ):ℝ:=s*exp (u*log g)
def relIntegrand(s g u:ℝ):ℝ:=log g*(scaledPath s g u*K1 (scaledPath s g u))

theorem rel_deriv(s g u:ℝ):HasDerivAt (fun u=>kernel (scaledPath s g u))
    (relIntegrand s g u) u:=by
  have D:HasDerivAt (scaledPath s g) (scaledPath s g u*log g) u:=by
    unfold scaledPath
    apply (((hasDerivAt_id' u).mul_const (log g)).exp.const_mul s).congr_deriv
    ring
  apply ((dK (scaledPath s g u)).comp u D).congr_deriv
  unfold relIntegrand
  ring

theorem rel_measurable(s g:ℝ):Measurable (relIntegrand s g):=by
  have H:Continuous K1:=continuous_iff_continuousAt.mpr (fun x=>(dK1 x).continuousAt)
  unfold relIntegrand scaledPath
  fun_prop

theorem rel_bound(s g u:ℝ):|relIntegrand s g u|≤16*Cbound*|log g|:=by
  unfold relIntegrand
  rw [abs_mul]
  have H:=mul_le_mul_of_nonneg_left (slope_uniform (scaledPath s g u)) (abs_nonneg (log g))
  linarith only [H]

theorem rel_exact(s g:ℝ)(G:0<g):kernel (s*g)-kernel s=∫u in (0:ℝ)..1,relIntegrand s g u:=by
  have L:IntervalIntegrable (relIntegrand s g) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (unit_integrable (rel_measurable s g) _ (fun u _=>rel_bound s g u))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>rel_deriv s g u) L]
  simp [scaledPath,exp_log G]

theorem rel_global(s g:ℝ)(G:0<g):|kernel (s*g)-kernel s|≤16*Cbound*|log g|:=by
  rw [rel_exact s g G,intervalIntegral.integral_of_le zero_le_one]
  change |∫u,relIntegrand s g u ∂unitMeasure|≤16*Cbound*|log g|
  calc
    _≤∫u,‖relIntegrand s g u‖ ∂unitMeasure:=norm_integral_le_integral_norm _
    _≤∫u,16*Cbound*|log g| ∂unitMeasure:=integral_mono_ae
      ((unit_integrable (rel_measurable s g) _ (fun u _=>rel_bound s g u)).norm)
      (integrable_const _) (Eventually.of_forall (rel_bound s g))
    _=_:=by simp [unitMeasure]

theorem rel_strong(g:ℝ)(G:0<g):
    Tendsto (fun s:ℝ=>kernel (s*g)-kernel s) atTop (𝓝 (2*log g)):=by
  simp_rw [rel_exact _ g G,intervalIntegral.integral_of_le zero_le_one]
  have H:Tendsto (fun s:ℝ=>∫u,relIntegrand s g u ∂unitMeasure) atTop
      (𝓝 (∫_:ℝ,2*log g ∂unitMeasure)):=by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun s=>(rel_measurable s g).aestronglyMeasurable)
    · exact ⟨16*Cbound*|log g|,Eventually.of_forall (fun s=>Eventually.of_forall (rel_bound s g))⟩
    · exact Eventually.of_forall (fun u=>by
        have A:Tendsto (fun s:ℝ=>scaledPath s g u) atTop atTop:=by
          unfold scaledPath
          simpa [mul_comm] using (tendsto_id.const_mul_atTop (exp_pos (u*log g)))
        unfold relIntegrand
        have B:=(slope_strong.comp A).const_mul (log g)
        simpa [mul_comm] using B)
  simpa [unitMeasure] using H

theorem absolute_gap(s z:ℝ):kernel (s*z)=kernel (s*|z|):=by
  by_cases Z:0≤z
  · rw [abs_of_nonneg Z]
  · rw [abs_of_neg (lt_of_not_ge Z),mul_neg,kernel_even]
theorem signed_gap_global(s z:ℝ)(Z:z≠0):
    |kernel (s*z)-kernel s|≤16*Cbound*|log (|z|)|:=by
  rw [absolute_gap]
  exact rel_global s _ (abs_pos.mpr Z)
theorem signed_gap_strong(z:ℝ)(Z:z≠0):
    Tendsto (fun s:ℝ=>kernel (s*z)-kernel s) atTop (𝓝 (2*log |z|)):=by
  apply (rel_strong _ (abs_pos.mpr Z)).congr'
  filter_upwards with s
  rw [absolute_gap s z]

theorem fourth_scaled_strong:Tendsto (fun x:ℝ=>x^2*K2 x) atTop (𝓝 (-2:ℝ)):=by
  have H:=(J_positive_infty.const_mul (16:ℝ)).sub (slope_strong.const_mul (3:ℝ))
  have E:(16*(1/4:ℝ)-3*2) = -2:=by norm_num
  rw [E] at H
  apply H.congr'
  filter_upwards with x
  unfold J
  ring
theorem fourth_strong:Tendsto K2 atTop (𝓝 0):=by
  have H:=fourth_scaled_strong.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 X.ne')
theorem fourth_even(x:ℝ):K2 (-x)=K2 x:=by
  unfold K2
  apply tsum_congr
  intro j
  unfold b2
  ring_nf
theorem fourth_gap_strong(z:ℝ)(Z:z≠0):
    Tendsto (fun s:ℝ=>K2 (s*z)) atTop (𝓝 0):=by
  by_cases H:0<z
  · have A:Tendsto (fun s:ℝ=>s*z) atTop atTop:=by
      simpa [mul_comm] using (tendsto_id.const_mul_atTop H)
    exact fourth_strong.comp A
  · have H':0< -z:=neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) Z)
    have A:Tendsto (fun s:ℝ=>s*(-z)) atTop atTop:=by
      simpa [mul_comm] using (tendsto_id.const_mul_atTop H')
    have B:=fourth_strong.comp A
    apply B.congr'
    filter_upwards with s
    simp only [Function.comp_apply,mul_neg,fourth_even]
theorem fourth_zero:K2 0=12*moment 3:=by
  have H(j:ℕ):b2 j 0=12*(1/(p j)^3):=by
    have P:0<p j:=p_pos j
    unfold b2
    field_simp
    ring
  unfold K2
  simp_rw [H,tsum_mul_left,moment]

#print axioms rel_strong
#print axioms signed_gap_global
#print axioms fourth_scaled_strong
#print axioms fourth_gap_strong
end AdS5CFT4.Localization.MassStrongCurvature
