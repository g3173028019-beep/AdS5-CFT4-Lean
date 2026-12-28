import AdS5CFT4.Localization.RectangleMidpointUniform
import AdS5CFT4.Localization.MassLinear
import AdS5CFT4.Localization.InverseGapRegularAE
/-! All finite-rank Gaussian Weyl color averages of the conditional
mixed rectangular residue now have a genuine bounded integrable
representative. Actual almost-everywhere Cartan regularity, rather
than regularity of individual rational color terms, binds the measure. -/
noncomputable section
open MeasureTheory Filter Finset Complex
namespace AdS5CFT4.Localization.RectangleMidpoint
open RectangleRank
local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'
def scale {N:ℕ}(s:ℝ)(a:cartan N):cartan N:=fun i↦s*a i
theorem continuous_scale(N:ℕ)(s:ℝ):Continuous (scale (N:=N) s):=by
  unfold scale
  exact continuous_pi fun i↦continuous_const.mul (continuous_apply i)
theorem regular_scaled(N:ℕ){s:ℝ}(S:s≠0):
    ∀ᵐa:cartan N ∂weylMeasure N,Function.Injective (scale s a):=by
  have H:∀ᵐa:cartan N ∂weylMeasure N,Function.Injective a:=
    (withDensity_absolutelyContinuous _ _).ae_le (InverseGap.regular_ae N)
  filter_upwards [H] with a A
  intro i j E
  exact A (mul_left_cancel₀ S E)
theorem scaled_integrable {N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(s:ℝ):
    Integrable (fun a:cartan N↦smoothReadout p q (scale s a)) (weylMeasure N):=by
  let μ := Measure.map (scale (N:=N) s) (weylMeasure N)
  have H:(scale (N:=N) s) ⁻¹' Set.univ=Set.univ:=rfl
  have I:IsFiniteMeasure μ:=by
    dsimp [μ];infer_instance
  exact (integrable_map_measure (readout_measurable N P Q).aestronglyMeasurable
    (continuous_scale N s).aemeasurable).mp (integrable_readout P Q μ)
theorem actual_residue_measured {N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q){s:ℝ}(S:s≠0):
    (∫a:cartan N,(∑i:Fin N,residueRank p q (scale s a) i).re ∂weylMeasure N)/partition N=
      (∫a:cartan N,smoothReadout p q (scale s a) ∂weylMeasure N)/partition N:=by
  congr 1
  apply integral_congr_ae
  filter_upwards [regular_scaled N S] with a A
  exact (true_conditional_orbit P Q _ A).symm
theorem actual_residue_integrable {N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q){s:ℝ}(S:s≠0):
    Integrable (fun a:cartan N↦(∑i:Fin N,residueRank p q (scale s a) i).re) (weylMeasure N):=by
  apply (scaled_integrable (N:=N) P Q s).congr
  filter_upwards [regular_scaled N S] with a A
  exact true_conditional_orbit P Q _ A
#print axioms actual_residue_measured
#print axioms actual_residue_integrable
end AdS5CFT4.Localization.RectangleMidpoint
