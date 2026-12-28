import AdS5CFT4.Moduli.LLMDiskRearrangement
/-! Equality in the same-area scalar bound is rigid modulo a
Lebesgue-null subset. The actual boundary sphere is null, and the
strict radial comparison detects every nontrivial off-boundary
change of the black domain. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Rearrangement
open Real Metric Set MeasureTheory Filter

theorem inside_strict {w p:ℂ}{y R:ℝ}(hy:0<y)(h:p∈closedBall w R)(off:dist p w≠R):
    rad y R<kernel w y p:=by
  rw [radial_distance]
  exact strict_radial hy dist_nonneg (lt_of_le_of_ne (mem_closedBall.mp h) off)

theorem contrast_eq_iff(D:Set ℂ)(w p:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)(off:dist p w≠R):
    contrast D w y R p=contrast (closedBall w R) w y R p ↔
      (p∈D ↔ p∈closedBall w R):=by
  by_cases hD:p∈D <;> by_cases hB:p∈closedBall w R
  · simp [contrast,hD,hB]
  · have hn:kernel w y p-rad y R≠0:=by linarith [outside_disk hy hr hB]
    simp [contrast,hD,hB,hn]
  · have hn:0≠kernel w y p-rad y R:=by linarith [inside_strict hy hB off]
    simp [contrast,hD,hB,hn]
  · simp [contrast,hD,hB]

theorem off_sphere_ae(w:ℂ)(R:ℝ):∀ᵐ p:ℂ ∂volume,dist p w≠R:=by
  rw [ae_iff]
  simpa only [not_not,Metric.sphere] using Measure.addHaar_sphere (volume:Measure ℂ) w R

theorem exact_equality_iff {D:Set ℂ}(dm:MeasurableSet D)(w:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)
    (area:volume D=volume (closedBall w R)):
    filling D w y=filling (closedBall w R) w y ↔
      ∀ᵐ p:ℂ ∂volume,(p∈D ↔ p∈closedBall w R):=by
  have df:volume D≠⊤:=by rw [area];exact measure_closedBall_lt_top.ne
  have E:((∫p,contrast D w y R p)=∫p,contrast (closedBall w R) w y R p) ↔
      filling D w y=filling (closedBall w R) w y:=by
    rw [contrast_integral dm df w hy,contrast_integral measurableSet_closedBall measure_closedBall_lt_top.ne w hy,area]
    exact sub_left_inj
  rw [←E,integral_eq_iff_of_ae_le (contrast_integrable dm df w hy)
    (contrast_integrable measurableSet_closedBall measure_closedBall_lt_top.ne w hy)
    (.of_forall (fun p=>contrast_bound D w p hy hr))]
  constructor
  · intro H
    filter_upwards [off_sphere_ae w R,H] with p off e
    exact (contrast_eq_iff D w p hy hr off).mp e
  · intro H
    filter_upwards [off_sphere_ae w R,H] with p off e
    exact (contrast_eq_iff D w p hy hr off).mpr e

theorem scalar_minimum_unique_ae {D:Set ℂ}(dm:MeasurableSet D)(w:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)
    (area:volume D=volume (closedBall w R)):
    zfield D w y=(y^2-R^2)/(2*(R^2+y^2)) ↔
      ∀ᵐ p:ℂ ∂volume,(p∈D ↔ p∈closedBall w R):=by
  rw [←exact_equality_iff dm w hy hr area,exact_disk_value w hy hr,zfield]
  have E:0<R^2+y^2:=by positivity
  rw [show (y^2-R^2)/(2*(R^2+y^2))=1/2-R^2/(R^2+y^2) by field_simp;ring]
  exact sub_right_inj

#print axioms exact_equality_iff
#print axioms scalar_minimum_unique_ae
end AdS5CFT4.Moduli.LLM.Rearrangement
