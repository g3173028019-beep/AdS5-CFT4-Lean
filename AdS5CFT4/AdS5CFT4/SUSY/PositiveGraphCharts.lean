import AdS5CFT4.SUSY.IntegratedGraphL1
import AdS5CFT4.SUSY.FoldedGraph

/-! # A Euclidean graph with a controlled positive interior chart
Absolute integrability of the physical graph, not just finiteness of
one coefficient, is what licenses swapping integrated external legs.
Positivity is used only for these Euclidean box and ladder graphs. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedFrame
open Localization.BoxParameter Localization.BoxRadial BoxPeriod

theorem from_positive_chart {F:Graph} (M:Measurable (pair F)) (g:ℝ→ℝ→ℝ)
    (rep:∀r:ℝ,0<r → ∀θ∈Ioo (0:ℝ) π, ang F r θ=g r θ)
    (pos:∀r∈Ioo (0:ℝ) 1,∀θ∈Ioo (0:ℝ) π,0≤g r θ)
    (si:∀r∈Ioo (0:ℝ) 1,Integrable (g r) angles)
    (ri:Integrable (fun r↦∫θ,g r θ ∂angles) μ)
    (kel:∀r:ℝ,1≤r → ∀θ∈Ioo (0:ℝ) π,g r θ=(r^2)⁻¹*g r⁻¹ θ) : good F := by
  let S:=fun r:ℝ↦∫θ,g r θ ∂angles
  have law (r:ℝ)(R:1≤r) : S r=(r^2)⁻¹*S r⁻¹ := by
    unfold S;rw [←integral_const_mul];exact setIntegral_congr_fun measurableSet_Ioo (fun θ h↦kel r R θ h)
  have T:Integrable S half := (full_of_kelvin S ri law).1
  have p (r:ℝ)(R:0<r)(d:r≠1)(θ:ℝ)(hθ:θ∈Ioo (0:ℝ) π):0≤g r θ := by
    rcases lt_or_gt_of_ne d with h|h
    · exact pos r ⟨R,h⟩ θ hθ
    · rw [kel r h.le θ hθ];exact mul_nonneg (by positivity) (pos r⁻¹ ⟨inv_pos.mpr R,(inv_lt_one₀ R).mpr h⟩ θ hθ)
  apply from_polar M
  · intro r R d
    have I:Integrable (g r) angles := by
      rcases lt_or_gt_of_ne d with h|h
      · exact si r ⟨R,h⟩
      · apply ((si r⁻¹ ⟨inv_pos.mpr R,(inv_lt_one₀ R).mpr h⟩).const_mul ((r^2)⁻¹)).congr
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) π))] with θ hθ
        exact (kel r h.le θ hθ).symm
    exact I.congr ((ae_restrict_mem measurableSet_Ioo).mono (fun θ hθ↦(rep r R θ hθ).symm))
  · apply T.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))),half.ae_ne 1] with r hr hd
    apply setIntegral_congr_fun measurableSet_Ioo;intro θ hθ
    change g r θ=|ang F r θ|
    rw [rep r hr θ hθ,abs_of_nonneg (p r hr hd θ hθ)]

#print axioms from_positive_chart
end AdS5CFT4.SUSY.IntegratedFrame
