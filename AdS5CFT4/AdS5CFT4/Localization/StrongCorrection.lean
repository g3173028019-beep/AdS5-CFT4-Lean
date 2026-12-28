import AdS5CFT4.Localization.StrongCoupling

/-! # First strong-coupling correction from the measured semicircle edge

Uniform control includes the moving endpoint v=2L: rationalization is used
only when its radicand is nonnegative; the omitted tail is bounded separately.
This is a planar field-theory prediction, not a string fluctuation computation. -/
open Filter Real MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization

def edgeRadialWeight (v : ℝ) : ℝ := exp (-v)*√v*v
private def ratioDiff (L v : ℝ) : ℝ := L*(√(2-v/L)-√2)

private theorem edgeRadialWeight_eq :
    edgeRadialWeight =ᵐ[volume.restrict (Ioi 0)] (fun v : ℝ ↦ exp (-v)*v^((5/2:ℝ)-1)) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  have h : 0<v := hv
  rw [show (5/2:ℝ)-1=1/2+1 by norm_num, Real.rpow_add_one h.ne', ← Real.sqrt_eq_rpow]
  unfold edgeRadialWeight; ring

theorem edgeRadialWeight_int : IntegrableOn edgeRadialWeight (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := (5/2:ℝ)) (by norm_num)).congr edgeRadialWeight_eq.symm

theorem edgeRadialWeight_value : (∫ v in Ioi (0:ℝ), edgeRadialWeight v) = 3*√π/4 := by
  rw [integral_congr_ae edgeRadialWeight_eq, ← Real.Gamma_eq_integral (by norm_num : (0:ℝ)<5/2)]
  rw [show (5/2:ℝ)=3/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3/2:ℝ)=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma rationalEdge (L v : ℝ) (hL : 0<L) (h : 0≤2-v/L) :
    ratioDiff L v = -v/(√(2-v/L)+√2) := by
  apply (eq_div_iff (by positivity : √(2-v/L)+√2≠0)).2
  rw [ratioDiff]
  calc
    _ = L*((√(2-v/L))^2-(√2)^2) := by ring
    _ = _ := by rw [Real.sq_sqrt h,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; field_simp; ring

private theorem ratioDiff_bound {L v : ℝ} (hL : 0<L) (hv : 0≤v) : |ratioDiff L v| ≤ v := by
  by_cases h : 0≤2-v/L
  · rw [rationalEdge _ _ hL h, abs_div, abs_neg, abs_of_nonneg hv, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    have H : 1 ≤ √2 := by norm_num
    exact le_mul_of_one_le_right hv (by linarith [Real.sqrt_nonneg (2-v/L)])
  · rw [ratioDiff, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
    simp only [zero_sub,abs_mul,abs_neg,abs_of_pos hL,abs_of_nonneg (Real.sqrt_nonneg _)]
    have H : 2 < v/L := by linarith
    have H' := (lt_div_iff₀ hL).1 H
    have h2 : √2 ≤ 2 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h2 hL.le]

private theorem ratioDiff_limit (v : ℝ) :
    Tendsto (fun L : ℝ ↦ ratioDiff L v) atTop (𝓝 (-v/(2*√2))) := by
  have ht : Tendsto (fun L : ℝ ↦ v/L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul v
  have hrad := ((tendsto_const_nhds (x := (2:ℝ))).sub ht).sqrt
  have H := (tendsto_const_nhds (x := -v)).div (hrad.add_const (√2)) (by positivity)
  simp only [sub_zero, ←two_mul] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2))]
    with L hL hv
  exact (rationalEdge _ _ hL (by linarith)).symm

private theorem edge_correction_limit :
    Tendsto (fun L : ℝ ↦ ∫ v in Ioi (0:ℝ), (exp (-v)*√v)*ratioDiff L v)
      atTop (𝓝 ((-1/(2*√2))*(3*√π/4))) := by
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (l := (atTop : Filter ℝ))
    (F := fun L v ↦ (exp (-v)*√v)*ratioDiff L v)
    (f := fun v ↦ (-1/(2*√2))*edgeRadialWeight v) edgeRadialWeight
    (Filter.Eventually.of_forall (fun _ ↦ by fun_prop [ratioDiff])) ?_ edgeRadialWeight_int ?_
  · rwa [integral_const_mul, edgeRadialWeight_value] at H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    change ‖exp (-v)*√v*ratioDiff L v‖ ≤ exp (-v)*√v*v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0≤exp (-v)*√v)]
    exact mul_le_mul_of_nonneg_left (ratioDiff_bound hL (le_of_lt hv)) (by positivity)
  · apply Filter.Eventually.of_forall; intro v
    convert (ratioDiff_limit v).const_mul (exp (-v)*√v) using 1
    unfold edgeRadialWeight; ring

private lemma edgeCoeff : (2/π)*(√2*(√π/2))=√(2/π) := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
  have hπ := Real.sq_sqrt Real.pi_pos.le
  field_simp (disch := positivity)
  exact hπ

private theorem correction_change (L : ℝ) (hL : 0<L) :
    (2/π)*(∫ v in Ioi (0:ℝ), (exp (-v)*√v)*ratioDiff L v) =
      L*(L*√L*exp (-L)*besselRatio ((L/2)^2) - √(2/π)) := by
  have hh (v : ℝ) :
      (exp (-v)*√v)*ratioDiff L v = L*(edge L v - √2*(exp (-v)*√v)) := by
    unfold ratioDiff edge; ring
  simp_rw [hh]
  rw [integral_const_mul, integral_sub (edge_integrable hL) (edge_gamma_int.const_mul _),
    integral_const_mul, edge_gamma_value, ← semicircle_laplace, edge_change_variables L hL,
    ← edgeCoeff]
  ring

/-- The first relative correction to the exp(√λ) prefactor is −3/(8√λ).
In this theorem L=√λ. -/
theorem planar_strong_first_correction :
    Tendsto (fun L : ℝ ↦ L*(L*√L*exp (-L)*besselRatio ((L/2)^2) / √(2/π) - 1))
      atTop (𝓝 (-3/8)) := by
  have H := (edge_correction_limit.const_mul (2/π)).div_const (√(2/π))
  have hc : (2/π)*((-1/(2*√2))*(3*√π/4))/√(2/π)=(-3/8:ℝ) := by
    rw [← edgeCoeff]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp (disch := positivity)
    <;> nlinarith [h]
  rw [hc] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [correction_change L hL]
  have hp : √(2/π)≠0 := by positivity
  field_simp

#print axioms planar_strong_first_correction
end AdS5CFT4.Localization
