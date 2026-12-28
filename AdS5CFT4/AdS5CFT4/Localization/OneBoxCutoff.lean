import AdS5CFT4.Localization.OneBoxPositive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! The non-absolutely-integrable odd part of an individual simple pole
has a zero symmetric cutoff limit even when its centre is shifted.
This avoids silently splitting a convergent physical integral into
nonexistent separate Lebesgue integrals. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

def oddPole(b x:ℝ):ℝ:=(x-b)/(1+(x-b)^2)

theorem odd_continuous(b:ℝ):Continuous (oddPole b):=by
  unfold oddPole
  exact (continuous_id.sub continuous_const).div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun x↦by change (1:ℝ)+(x-b)^2≠0;positivity)

theorem odd_primitive(b x:ℝ):
    HasDerivAt (fun t:ℝ↦Real.log (1+(t-b)^2)/2) (oddPole b x) x:=by
  have H:=((((hasDerivAt_id' x).sub_const b).pow 2).const_add 1).log (by change (1:ℝ)+(x-b)^2≠0;positivity)
  have E:=H.div_const 2
  convert E using 1
  unfold oddPole
  simp
  ring

theorem odd_cutoff_value(b R:ℝ):
    (∫x:ℝ in -R..R,oddPole b x)=Real.log ((1+(R-b)^2)/(1+(-R-b)^2))/2:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _↦odd_primitive b x)
    ((odd_continuous b).intervalIntegrable _ _)]
  rw [Real.log_div (by positivity) (by positivity)]
  ring

theorem cutoff_ratio(b:ℝ):
    Tendsto (fun R:ℝ↦(1+(R-b)^2)/(1+(-R-b)^2)) atTop (𝓝 1):=by
  have T:Tendsto (fun R:ℝ↦R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have A:=T.pow 2
  have B: Tendsto (fun R:ℝ↦1-b*R⁻¹) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.sub (T.const_mul b)
  have C:Tendsto (fun R:ℝ↦ -1-b*R⁻¹) atTop (𝓝 (-1)):=by
    simpa using tendsto_const_nhds.sub (T.const_mul b)
  have D:=((A.add (B.pow 2)).div (A.add (C.pow 2)) (by norm_num))
  simp at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R HR
  change ((R^2)⁻¹+(1-b*R⁻¹)^2)/((R^2)⁻¹+(-1-b*R⁻¹)^2) = _
  have P:0 < (R^2)⁻¹+(-1-b*R⁻¹)^2:=by positivity
  field_simp [ne_of_gt HR,ne_of_gt P]

theorem odd_cutoff_zero(b:ℝ):
    Tendsto (fun R:ℝ↦∫x:ℝ in -R..R,oddPole b x) atTop (𝓝 0):=by
  simp_rw [odd_cutoff_value]
  have H:ContinuousAt Real.log 1:=Real.continuousAt_log one_ne_zero
  simpa using (H.tendsto.comp (cutoff_ratio b)).div_const 2

theorem lorentz_cutoff_pi(b:ℝ):
    Tendsto (fun R:ℝ↦∫x:ℝ in -R..R,(1+(x-b)^2)⁻¹) atTop (𝓝 Real.pi):=by
  rw [←lorentz_integral b]
  exact intervalIntegral_tendsto_integral (lorentz_integrable b) tendsto_neg_atTop_atBot tendsto_id

#print axioms odd_cutoff_zero
end AdS5CFT4.Localization.OneBox
