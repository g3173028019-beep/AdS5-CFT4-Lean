import AdS5CFT4.Localization.JointHermiteMovingStrong
import AdS5CFT4.Localization.MovingBarnesUniform
/-! Actual zero-instanton N=4 integrated response, with all original
ordered Cartan pairs and normalized Weyl measure. The rank and
coupling can go to infinity together in ANY rate. This concerns
the perturbative matrix observable, not the full modular candidate. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.MovingBarnes
open JointHermite MassKernel MassLaplacianKernel

/-- This is exactly the historical JointHermiteGap.measuredJ
definition, without importing its older unrelated polynomial
kernel dependency. All J and original measure definitions are shared. -/
def actualJ(n:ℕ)(s:ℝ):ℝ:=
  (∫x:cartan (n+2),∑i:Fin (n+2),∑j:Fin (n+2),J (s*(x i-x j)) ∂weylMeasure (n+2))/partition (n+2)

theorem actual_observed(n:ℕ)(s:ℝ):
    actualJ n s=observed n (fun p↦J (s*(p.1-p.2))):=by
  unfold actualJ observed
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ordered_observation n (fun p↦J (s*(p.1-p.2))) x]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases H:i=j
  · subst j;simp [J_zero]
  · simp [H]

theorem actual_scaled(n:ℕ)(u:ℝ):
    actualJ n (u*scale (n+2))/(n+2:ℝ)^2=gapAverage (n+2) (fun z↦J (u*z)):=by
  let g:=fun z:ℝ↦J (u*z)
  let C:=193+3*MassKernel.moment 3
  have M:0≤MassKernel.moment 3:=tsum_nonneg (fun j↦by have P:=p_pos j;positivity)
  have C0:0≤C:=by unfold C;positivity
  have A:∀z:ℝ,|g z|≤C*(1+z^2):=by
    intro z
    exact (J_uniform_bound _).trans (by change C≤C*(1+z^2); nlinarith [mul_nonneg C0 (sq_nonneg z)])
  have F:=scaled_gap_test (n+2) g (J_measurable.comp (measurable_const.mul measurable_id)) C0 A
  rw [actual_observed]
  have E:(fun p:ℝ×ℝ↦J (u*scale (n+2)*(p.1-p.2)))=(fun p↦g (scaledGap (n+2) p)):=by
    funext p
    unfold g scaledGap
    rw [mul_assoc]
  rw [E,actual_joint_observed n _ F]
  unfold gapAverage
  push_cast
  rfl

theorem measured_joint_strong(u:ℕ→ℝ)(U:Tendsto u atTop atTop):
    Tendsto (fun n:ℕ↦actualJ n (u n*scale (n+2))/(n+2:ℝ)^2) atTop (𝓝 (1/4:ℝ)):=by
  simp_rw [actual_scaled]
  have C0:0≤193+3*MassKernel.moment 3:=by
    have H:0≤MassKernel.moment 3:=tsum_nonneg (fun j↦by have P:=p_pos j;positivity)
    positivity
  exact moving_strong J J_measurable (1/4) _ C0 J_uniform_bound uniform_far u U

/-- Physical positive 't Hooft coupling sequence: s_N=√λ_N/(4π√N).
No assumed relation between the rate of growth of λ and rank. -/
theorem physical_moving_lambda(lam:ℕ→ℝ)(L:Tendsto lam atTop atTop):
    Tendsto (fun n:ℕ↦actualJ n (sqrt (lam n)/(4*π*sqrt (n+2:ℝ)))/(n+2:ℝ)^2)
      atTop (𝓝 (1/4:ℝ)):=by
  let u:=fun n:ℕ↦sqrt (lam n)/(4*π)
  have A:Tendsto u atTop atTop:=(tendsto_sqrt_atTop.comp L).atTop_div_const (by positivity)
  apply (measured_joint_strong u A).congr
  intro n
  have E:u n*scale (n+2)=sqrt (lam n)/(4*π*sqrt (n+2:ℝ)):=by
    unfold u scale
    push_cast
    ring
  rw [E]

/-- Fixed bare g_YM (constant positive s) is in this same genuine
simultaneous regime, not a claim about the instanton-completed
fixed-tau strong coupling result. -/
theorem fixed_bare_strong(s:ℝ)(S:0<s):
    Tendsto (fun n:ℕ↦actualJ n s/(n+2:ℝ)^2) atTop (𝓝 (1/4:ℝ)):=by
  let u:=fun n:ℕ↦s*sqrt (n+2:ℝ)
  have H:Tendsto (fun n:ℕ↦(n+2:ℝ)) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have A:Tendsto u atTop atTop:=(tendsto_sqrt_atTop.comp H).const_mul_atTop S
  apply (measured_joint_strong u A).congr
  intro n
  have E:u n*scale (n+2)=s:=by
    unfold u scale
    push_cast
    field_simp [show sqrt (n+2:ℝ)≠0 from (sqrt_pos.2 (by positivity)).ne']
  rw [E]
#print axioms actual_scaled
#print axioms measured_joint_strong
#print axioms physical_moving_lambda
#print axioms fixed_bare_strong
end AdS5CFT4.Localization.MovingBarnes
