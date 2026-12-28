import AdS5CFT4.Localization.PilchWarnerRadial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Controlled UV and enhançon-end asymptotics of the actual PW p(c)
Use the true compact integral from PilchWarnerRadial, not an
asymptotic cancellation of its logarithmic closed form. The
integrand is uniformly between 0 and 1 for c>1. In the IR,
c times the integrand has a uniform bound on c≥2 and tends
to 1−t². The exact limits p→1 (UV), c p→2/3 (IR) follow by
actual dominated convergence. These are the γ=0 physical branch.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerLimits
open PilchWarnerRadial

theorem rational_bound {c t:ℝ}(C:1<c)(T:t∈Icc (0:ℝ) 1):
    0≤rational c t ∧ rational c t≤1:=by
  unfold rational
  have P:0<c:=by linarith
  have Q:0≤1-t^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (add_nonneg zero_le_one T.1)]
  have D:=gap_pos C T
  constructor
  · positivity
  · apply (div_le_iff₀ D).2
    nlinarith only [mul_nonneg (by linarith :0≤c-1) P.le,mul_nonneg (by linarith :0≤c-1) (sq_nonneg t)]

theorem uv_limit:Tendsto p (𝓝[>] (1:ℝ)) (𝓝 1):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (l:=𝓝[>] (1:ℝ)) (F:=rational) (f:=fun _:ℝ ↦(1:ℝ)) (fun _ ↦(1:ℝ))
    (Filter.Eventually.of_forall (fun c ↦(by unfold rational;fun_prop : Measurable (rational c)).aestronglyMeasurable)) ?_
    (integrable_const _) ?_
  · have A:(∫_t:ℝ,(1:ℝ) ∂volume.restrict (Ioc (0:ℝ) 1))=1:=by
      rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const]
      norm_num
    rw [A] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with c C
    rw [←intervalIntegral.integral_of_le zero_le_one,actual_integral C.out]
  · filter_upwards [self_mem_nhdsWithin] with c C
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t T
    have R:=rational_bound C.out ⟨T.1.le,T.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg R.1]
    exact R.2
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,
      (volume.ae_ne (1:ℝ)).filter_mono (ae_mono Measure.restrict_le_self)] with t T N
    have D:0<1-t^2:=by nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne T.2 N)) (show 0<1+t by linarith [T.1])]
    have E:ContinuousAt (fun c:ℝ ↦rational c t) 1:=by
      unfold rational
      fun_prop (disch:=simpa using D.ne')
    have L:=E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    have R:rational 1 t=1:=by unfold rational;simp [D.ne']
    rw [R] at L
    exact L

theorem scaled_bound {c t:ℝ}(C:2≤c)(T:t∈Icc (0:ℝ) 1):
    0≤c*rational c t ∧ c*rational c t≤2:=by
  have C0:1<c:=by linarith
  have P:0<c:=by linarith
  have D:=gap_pos C0 T
  have T0:0≤1-t^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (add_nonneg zero_le_one T.1)]
  have H:t^2≤1:=by linarith only [T0]
  constructor
  · exact mul_nonneg P.le (rational_bound C0 T).1
  · unfold rational
    rw [←mul_div_assoc]
    apply (div_le_iff₀ D).2
    nlinarith only [mul_nonneg (sq_nonneg c) (sq_nonneg t),H,sq_nonneg (c-2),
      show 0≤c-2 by linarith]

theorem scaled_point (t:ℝ):
    Tendsto (fun c:ℝ ↦c*rational c t) atTop (𝓝 (1-t^2)):=by
  have H:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have L:=((H.const_mul t).pow 2)
  simp only [mul_zero,zero_pow (by decide:2≠0)] at L
  have D:= (tendsto_const_nhds (x:=(1:ℝ))).sub L
  rw [sub_zero] at D
  have U: Tendsto (fun c:ℝ ↦(1-t^2)/(1-(t*c⁻¹)^2)) atTop (𝓝 ((1-t^2)/1)):=
    tendsto_const_nhds.div D one_ne_zero
  rw [div_one] at U
  apply U.congr'
  filter_upwards [eventually_gt_atTop (max 1 |t|)] with c C
  have P:0<c:=lt_trans zero_lt_one ((le_max_left _ _).trans_lt C)
  have T:|t|<c:=(le_max_right _ _).trans_lt C
  have D:0<c^2-t^2:=sub_pos.mpr ((sq_lt_sq).2 (by rwa [abs_of_pos P]))
  unfold rational
  field_simp [P.ne',D.ne'] <;>ring

theorem ir_limit:Tendsto (fun c:ℝ ↦c*p c) atTop (𝓝 (2/3)):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (l:=atTop) (F:=fun c:ℝ ↦fun t:ℝ ↦c*rational c t) (f:=fun t ↦1-t^2) (fun _ ↦(2:ℝ))
    (Filter.Eventually.of_forall (fun c ↦(by unfold rational;fun_prop : Measurable (fun t:ℝ ↦c*rational c t)).aestronglyMeasurable)) ?_
    (integrable_const _) (Filter.Eventually.of_forall scaled_point)
  · have A:(∫t:ℝ,1-t^2 ∂volume.restrict (Ioc (0:ℝ) 1))=2/3:=by
      have I:IntervalIntegrable (fun t:ℝ ↦t^2) volume 0 1:=(continuous_id.pow 2).intervalIntegrable _ _
      rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_sub intervalIntegrable_const I,intervalIntegral.integral_const,integral_pow]
      norm_num
    rw [A] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with c C
    rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,actual_integral C]
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with c C
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t T
    have R:=scaled_bound C ⟨T.1.le,T.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg R.1]
    exact R.2

#print axioms uv_limit
#print axioms ir_limit
end AdS5CFT4.Localization.PilchWarnerLimits
