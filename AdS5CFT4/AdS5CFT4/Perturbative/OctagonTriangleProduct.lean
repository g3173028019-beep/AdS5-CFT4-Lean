import AdS5CFT4.Perturbative.OctagonTriangleReduction
import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine joint positive Feynman parameter measure and product
Fubini for the physical symmetric massless triangle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set MeasureTheory Filter

def projectivePair(t:ℝ)(p:ℝ×ℝ):ℝ:=projectiveKernel t p.2 p.1
def positiveMeasure:Measure ℝ:=volume.restrict (Ioi 0)
local instance : SFinite positiveMeasure := by unfold positiveMeasure; infer_instance

theorem projectivePair_meas(t:ℝ):Measurable (projectivePair t):=by
  unfold projectivePair projectiveKernel
  fun_prop

theorem projectivePair_L1(h:ℝ)(H:0<h):
    Integrable (projectivePair (massRatio h)) (positiveMeasure.prod positiveMeasure):=by
  let t:=massRatio h
  have T:0<t:=(ratio_bounds h H).1
  apply (integrable_prod_iff (projectivePair_meas t).aestronglyMeasurable).mpr
  constructor
  · unfold positiveMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y Y
    exact projective_ray_L1 t y T Y
  · unfold positiveMeasure
    have A:=projectiveRay_L1 t T (duDensity_L1 1 h H)
    apply A.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y Y
    have E:(∫x in Ioi 0,‖projectivePair t (y,x)‖)=
        ∫x in Ioi 0,projectiveKernel t x y:=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x X
      have P:0<x:=X
      have Q:0<y:=Y
      change ‖projectiveKernel t x y‖=projectiveKernel t x y
      rw [Real.norm_of_nonneg]
      unfold projectiveKernel
      positivity
    exact (projective_ray_integral t y T Y).symm.trans E.symm

theorem actual_projective_triangle(h:ℝ)(H:0<h):
    (∫p,projectivePair (massRatio h) p ∂positiveMeasure.prod positiveMeasure)=phi1 (massRatio h):=by
  rw [integral_prod _ (projectivePair_L1 h H)]
  exact physical_triangle h H

#print axioms actual_projective_triangle
end AdS5CFT4.Perturbative.Octagon
