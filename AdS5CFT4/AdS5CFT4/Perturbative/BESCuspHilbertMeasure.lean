import AdS5CFT4.Perturbative.BESCuspDressingKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
/-! # The actual finite positive thermal measure for the BES equation.
Unlike a small-coupling sup-norm contraction argument, the weighted
Hilbert space L²(dμ), μ=z(t)dt on t>0, exposes a positive Bessel-Gram
structure. The genuine measure and embedding L²→L¹ are defined from
the independently integrated Bose factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
def thermalMeasure:Measure ℝ:=(volume.restrict (Ioi (0:ℝ))).withDensity (fun t=>ENNReal.ofReal (z t))
theorem thermal_measure_integral(f:ℝ→ℝ):
    (∫t, f t ∂thermalMeasure)=∫t in Ioi (0:ℝ),z t*f t:=by
  unfold thermalMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (z_meas.ennreal_ofReal) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [ENNReal.toReal_ofReal (z_pos T),smul_eq_mul]
instance thermal_finite:IsFiniteMeasure thermalMeasure:=by
  constructor
  unfold thermalMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have E:=z_L1.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at E
  apply lt_of_le_of_lt _ E
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (z x)≤‖z x‖ₑ
  rw [←ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)
abbrev H:=Lp ℝ 2 thermalMeasure
def massHalf:ℝ:=(thermalMeasure Set.univ ^ (1/2:ℝ)).toReal
theorem massHalf_nonneg:0≤massHalf:=ENNReal.toReal_nonneg
theorem H_L1(f:H):Integrable f thermalMeasure:=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
theorem H_L1bound(f:H):(∫t,‖f t‖ ∂thermalMeasure)≤massHalf*‖f‖:=by
  have E:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=1) (q:=2)
    (by norm_num) (Lp.aestronglyMeasurable f)
  have A:1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal=1/2:=by norm_num
  rw [A,eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)] at E
  have T:thermalMeasure univ ^ (1/2:ℝ)≠∞:=by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have D:=ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) T) E
  rw [←integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),ENNReal.toReal_mul,←Lp.norm_def] at D
  unfold massHalf
  linarith
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.H_L1bound
