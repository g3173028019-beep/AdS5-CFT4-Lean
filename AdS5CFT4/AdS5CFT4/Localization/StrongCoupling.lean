import AdS5CFT4.Localization.SemicircleLoop
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sharp strong-coupling circular Wilson asymptotic

At already-taken planar rank, set L=√λ and zoom into the upper spectral edge
y=2 by v=L(1−y/2). The transformed integrand vanishes beyond 2L, is uniformly
dominated by an explicitly integrable Gamma density, and gives the prefactor
as well as the exponential. No string-side saddle is used. -/
open Filter Real MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace AdS5CFT4.Localization

def edge (L v : ℝ) : ℝ := exp (-v)*√v*√(2-v/L)

theorem edge_gamma_int : IntegrableOn (fun v : ℝ ↦ exp (-v)*√v) (Ioi 0) := by
  simpa only [show (3/2:ℝ)-1=1/2 by norm_num, ← Real.sqrt_eq_rpow] using
    (Real.GammaIntegral_convergent (s := (3/2:ℝ)) (by norm_num))

theorem edge_gamma_value : (∫ v in Ioi (0:ℝ), exp (-v)*√v) = √π/2 := by
  have h := Real.Gamma_eq_integral (s := (3/2:ℝ)) (by norm_num)
  rw [show (3/2:ℝ)-1=1/2 by norm_num] at h
  simp only [← Real.sqrt_eq_rpow] at h
  rw [← h, show (3/2:ℝ)=(1/2)+1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

theorem edge_norm_le {L v : ℝ} (hL : 0<L) (hv : 0≤v) :
    ‖edge L v‖ ≤ √2 * (exp (-v)*√v) := by
  simp only [edge, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ exp (-v)*√v*√(2-v/L))]
  rw [mul_comm (√2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_sqrt (by linarith [div_nonneg hv hL.le])

theorem edge_integrable {L : ℝ} (hL : 0<L) : IntegrableOn (edge L) (Ioi 0) := by
  apply (edge_gamma_int.const_mul (√2)).mono' (by fun_prop [edge])
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact edge_norm_le hL (le_of_lt hv)

theorem edge_limit :
    Tendsto (fun L : ℝ ↦ ∫ v in Ioi (0:ℝ), edge L v) atTop (𝓝 (√2*(√π/2))) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (l := (atTop : Filter ℝ)) (F := edge)
    (f := fun v : ℝ ↦ √2*(exp (-v)*√v)) (fun v : ℝ ↦ √2*(exp (-v)*√v))
    (Filter.Eventually.of_forall (fun L ↦ by fun_prop [edge])) ?_
    (edge_gamma_int.const_mul (√2)) ?_
  · rw [integral_const_mul, edge_gamma_value] at h
    exact h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact edge_norm_le hL (le_of_lt hv)
  · apply Filter.Eventually.of_forall; intro v
    have ht : Tendsto (fun L : ℝ ↦ v/L) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul v
    have H := ((tendsto_const_nhds (x := (2:ℝ))).sub ht).sqrt
    simpa only [edge, sub_zero, mul_comm (√2)] using H.const_mul (exp (-v)*√v)

private theorem edge_truncate (g : ℝ → ℝ) (L : ℝ) (hL : 0<L) :
    (∫ v in Ioi (0:ℝ), edge L v*g v) = ∫ v in (0:ℝ)..(2*L), edge L v*g v := by
  rw [intervalIntegral.integral_of_le (by positivity)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro v hv
  have h : 2*L < v := lt_of_not_ge (fun hv' ↦ hv.2 ⟨hv.1,hv'⟩)
  have h' : 2-v/L ≤ 0 := by have := (lt_div_iff₀ hL).2 h; linarith
  simp [edge, Real.sqrt_eq_zero_of_nonpos h']

theorem edge_test_change (g : ℝ → ℝ) (L : ℝ) (hL : 0<L) :
    L*√L*exp (-L)*semicircle (fun y ↦ exp ((L/2)*y) * g (L*(1-y/2))) =
    (2/π) * ∫ v in Ioi (0:ℝ), edge L v*g v := by
  let F : ℝ → ℝ := fun y ↦ √(4-y^2) * (exp ((L/2)*y) * g (L*(1-y/2)))
  let J : ℝ := ∫ y in (-2:ℝ)..2, F y
  have hch : (∫ v in (0:ℝ)..(2*L), F (2-v/(L/2))) = (L/2)*J := by
    have H := intervalIntegral.integral_comp_sub_div (a := (0:ℝ)) (b := 2*L)
      F (show L/2≠0 by positivity) 2
    simpa only [show 2-(2*L)/(L/2)=(-2:ℝ) by field_simp; ring,
      zero_div, sub_zero, smul_eq_mul, J] using H
  have he (v : ℝ) (hv : 0≤v) : (√L*exp (-L)) * F (2-v/(L/2)) = 2*(edge L v*g v) := by
    have hs : √L*√(4-(2-v/(L/2))^2) = 2*√v*√(2-v/L) := by
      rw [← Real.sqrt_mul hL.le, show L*(4-(2-v/(L/2))^2)=4*v*(2-v/L) by field_simp; ring,
        Real.sqrt_mul (by positivity : 0≤4*v), Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    have hx : exp (-L)*exp ((L/2)*(2-v/(L/2))) = exp (-v) := by
      rw [← Real.exp_add]
      congr 1; field_simp; ring
    dsimp [F,edge]
    rw [show L*(1-(2-v/(L/2))/2) = v by field_simp; ring, ← mul_assoc, ← mul_assoc]
    rw [show √L*exp (-L)*√(4-(2-v/(L/2))^2)*exp ((L/2)*(2-v/(L/2))) =
      (√L*√(4-(2-v/(L/2))^2))*(exp (-L)*exp ((L/2)*(2-v/(L/2)))) by ring,
      hs,hx]
    ring
  have HH : (√L*exp (-L)) * ((L/2)*J) =
      2 * ∫ v in (0:ℝ)..(2*L), edge L v*g v := by
    rw [← hch, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro v hv
    apply he v
    exact (Set.uIcc_of_le (by positivity : 0≤2*L) ▸ hv).1
  rw [edge_truncate g L hL]
  change L*√L*exp (-L)*(1/(2*π)*J) = _
  linear_combination (1/π)*HH

theorem edge_change_variables (L : ℝ) (hL : 0<L) :
    L*√L*exp (-L)*semicircle (fun y ↦ exp ((L/2)*y)) =
    (2/π) * ∫ v in Ioi (0:ℝ), edge L v := by
  simpa only [mul_one] using edge_test_change (fun _ ↦ 1) L hL

/-- Sharp asymptotic in L=√λ, including the coefficient √(2/π). -/
theorem planar_strong_edge :
    Tendsto (fun L : ℝ ↦ L*√L*exp (-L)*besselRatio ((L/2)^2)) atTop
      (𝓝 (√(2/π))) := by
  have H := edge_limit.const_mul (2/π)
  have hc : (2/π)*(√2*(√π/2)) = √(2/π) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
    have hπ := Real.sq_sqrt Real.pi_pos.le
    have hpos : √π ≠ 0 := by positivity
    field_simp
    exact hπ
  rw [hc] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [← semicircle_laplace, edge_change_variables L hL]

/-- With the conventional physical coupling λ (planar limit taken first),
λ^(3/4)exp(−√λ)W_planar(λ) → √(2/π). -/
theorem planar_strong_coupling :
    Tendsto (fun lam : ℝ ↦ lam^(3/4:ℝ)*exp (-√lam)*besselRatio (lam/4)) atTop
      (𝓝 (√(2/π))) := by
  apply (planar_strong_edge.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  simp only [Function.comp_apply]
  have hs : (√lam/2)^2 = lam/4 := by rw [div_pow, Real.sq_sqrt hlam.le]; norm_num
  have hp : √lam*√(√lam) = lam^(3/4:ℝ) := by
    simp only [Real.sqrt_eq_rpow]
    rw [←Real.rpow_mul hlam.le, ←Real.rpow_add hlam]
    norm_num
  rw [hs,hp]

#print axioms planar_strong_coupling
end AdS5CFT4.Localization
