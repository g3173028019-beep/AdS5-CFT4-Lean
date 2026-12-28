import AdS5CFT4.Perturbative.MirrorLargeLengthCurvature
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The genuine finite-g local one-particle mirror integral as
L=R²→∞. The original driving phase is retained before dominated
scaling; arbitrary bounded continuous-at-zero transfer multiplier
is external physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_gap_near_lower{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q):
    ∃ d:ℝ,0<d ∧ ∀ v:ℝ,|v|≤d→gapCurvature g Q/2*v^2≤mirrorGap g Q v:=by
  have C:=gapCurvature_pos G N
  have H:=mirror_gap_quadratic G N (Ioi_mem_nhds (show gapCurvature g Q/2<gapCurvature g Q by linarith))
  obtain ⟨U,UN,HU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
  obtain ⟨d,D,DU⟩:=Metric.mem_nhds_iff.mp UN
  refine ⟨d/2,by positivity,?_⟩
  intro v V
  by_cases Z:v=0
  · simp [Z,mirrorGap_zero]
  · have A:v∈U:=DU (by rw [Metric.mem_ball,Real.dist_eq,sub_zero];linarith)
    have B:=HU ⟨A,Z⟩
    change gapCurvature g Q/2<mirrorGap g Q v/v^2 at B
    exact (lt_div_iff₀ (sq_pos_of_ne_zero Z)).mp B |>.le

theorem actual_scaled_mirror_gap{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q)(x:ℝ):
    Tendsto (fun R:ℝ=>R^2*mirrorGap g Q (x/R)) atTop (𝓝 (gapCurvature g Q*x^2)):=by
  by_cases Z:x=0
  · simp [Z,mirrorGap_zero]
  · have A:Tendsto (fun R:ℝ=>x/R) atTop (𝓝[≠] 0):=by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with R R0
        exact div_ne_zero Z R0.ne'
    have T:=((mirror_gap_quadratic G N).comp A).const_mul (x^2)
    rw [mul_comm (x^2)] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R R0
    change x^2*(mirrorGap g Q (x/R)/(x/R)^2)=R^2*mirrorGap g Q (x/R)
    field_simp [Z,R0.ne'] <;>ring

def mirrorNear(A:ℝ→ℝ)(g:ℝ)(Q:ℕ)(d R x:ℝ):ℝ:=
  if |x/R|≤d then A (x/R)*exp (-R^2*mirrorGap g Q (x/R)) else 0

theorem mirrorNear_meas{A:ℝ→ℝ}(M:Measurable A)(g:ℝ)(Q:ℕ)(d R:ℝ):Measurable (mirrorNear A g Q d R):=by
  unfold mirrorNear
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_id.div_const R)) measurable_const)
    ((M.comp (measurable_id.div_const R)).mul
      (continuous_exp.measurable.comp (measurable_const.mul ((mirrorGap_cont g Q).measurable.comp (measurable_id.div_const R)))))
    measurable_const

theorem mirrorNear_bound{A:ℝ→ℝ}{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q){d C R:ℝ}
    (D:∀v:ℝ,|v|≤d→gapCurvature g Q/2*v^2≤mirrorGap g Q v)
    (C0:0≤C)(B:∀v,|A v|≤C)(R0:0<R)(x:ℝ):
    ‖mirrorNear A g Q d R x‖≤C*exp (-(gapCurvature g Q/2)*x^2):=by
  unfold mirrorNear
  split_ifs with W
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul (B _) _ (exp_pos _).le C0
    apply exp_le_exp.mpr
    have H:=mul_le_mul_of_nonneg_left (D (x/R) W) (sq_nonneg R)
    rw [show R^2*(gapCurvature g Q/2*(x/R)^2)=gapCurvature g Q/2*x^2 by
      field_simp [R0.ne'] <;>ring] at H
    linarith
  · rw [norm_zero];positivity

theorem mirrorNear_limit{A:ℝ→ℝ}(H:ContinuousAt A 0){g:ℝ}(G:0<g){Q:ℕ}(N:0<Q)
    {d:ℝ}(D:0<d)(x:ℝ):
    Tendsto (fun R:ℝ=>mirrorNear A g Q d R x) atTop (𝓝 (A 0*exp (-gapCurvature g Q*x^2))):=by
  have A0:Tendsto (fun R:ℝ=>x/R) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
  have U:∀ᶠ R:ℝ in atTop,|x/R|≤d:=by
    have T:=(continuous_abs.tendsto 0).comp A0
    rw [abs_zero] at T
    have W:∀ᶠ R:ℝ in atTop,|x/R|<d:=T (Iio_mem_nhds D)
    exact W.mono (fun R H=>H.le)
  have J:=(H.tendsto.comp A0).mul ((continuous_exp.tendsto _).comp (actual_scaled_mirror_gap G N x).neg)
  rw [←neg_mul] at J
  apply J.congr'
  filter_upwards [U] with R W
  unfold mirrorNear
  rw [if_pos W]
  change A (x/R)*exp (-(R^2*mirrorGap g Q (x/R)))=A (x/R)*exp (-R^2*mirrorGap g Q (x/R))
  rw [neg_mul]

theorem mirrorNear_integral{A:ℝ→ℝ}(M:Measurable A)(H:ContinuousAt A 0){g:ℝ}(G:0<g){Q:ℕ}(N:0<Q)
    {d C:ℝ}(D0:0<d)(D:∀v:ℝ,|v|≤d→gapCurvature g Q/2*v^2≤mirrorGap g Q v)
    (C0:0≤C)(B:∀v,|A v|≤C):
    Tendsto (fun R:ℝ=>∫x:ℝ,mirrorNear A g Q d R x) atTop (𝓝 (A 0*sqrt (π/gapCurvature g Q))):=by
  rw [←integral_gaussian (gapCurvature g Q),←integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x:ℝ=>C*exp (-(gapCurvature g Q/2)*x^2))
  · exact Eventually.of_forall (fun R=>(mirrorNear_meas M g Q d R).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R R0
    exact ae_of_all _ (mirrorNear_bound G N D C0 B R0)
  · exact (integrable_exp_neg_mul_sq (show 0<gapCurvature g Q/2 by positivity [gapCurvature_pos G N])).const_mul C
  · exact ae_of_all _ (mirrorNear_limit H G N D0)

#print axioms mirrorNear_integral
end AdS5CFT4.Perturbative.MagnonRep.Mirror
