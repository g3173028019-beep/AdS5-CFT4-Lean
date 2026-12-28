import AdS5CFT4.Localization.DefectTransverseRenormalized
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Removal of the original finite straight-line length after genuine
DR subtraction, with the nonuniform corner at fixed τ kept exact. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace AdS5CFT4.Localization.DefectTransverseDimReg

theorem ratio_atTop (τ:ℝ):Tendsto (fun L:ℝ↦(L-τ)/(L+τ)) atTop (𝓝 1):=by
  have A:Tendsto (fun L:ℝ↦L+τ) atTop atTop:=tendsto_atTop_add_const_right _ τ tendsto_id
  have B:Tendsto (fun L:ℝ↦(L+τ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp A
  have C:Tendsto (fun L:ℝ↦1-(2*τ)*(L+τ)⁻¹) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.sub (B.const_mul (2*τ))
  apply C.congr'
  filter_upwards [eventually_gt_atTop (-τ)] with L H
  have N:L+τ≠0:=by linarith
  field_simp [N];ring

theorem log_ratio_limit {τ:ℝ}(T:0<τ):
    Tendsto (fun L:ℝ↦log (L-τ)-log (L+τ)) atTop (𝓝 0):=by
  have D:Tendsto (fun L:ℝ↦log ((L-τ)/(L+τ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,log_one] using
      ((continuousAt_log (by norm_num: (1:ℝ)≠0)).tendsto.comp (ratio_atTop τ))
  apply D.congr'
  filter_upwards [eventually_gt_atTop τ] with L H
  rw [Real.log_div (by linarith : L-τ≠0) (by linarith : L+τ≠0)]

theorem original_IR_limit {τ μ:ℝ}(T:0<τ)(M:0<μ):
    Tendsto (fun L:ℝ↦finite L τ μ) atTop (𝓝 (-(1+log (μ*τ)))):=by
  have H:=log_ratio_limit T
  unfold finite
  rw [Real.log_mul M.ne' T.ne']
  have D:Tendsto (fun L:ℝ↦ -(1+log μ+log τ+(log (L-τ)-log (L+τ))/2)) atTop
      (𝓝 (-(1+(log μ+log τ)))):=by
    have V:=H.div_const 2
    have C:Tendsto (fun _:ℝ↦1+log μ+log τ) atTop (𝓝 (1+log μ+log τ)):=tendsto_const_nhds
    simpa only [zero_div,add_zero,add_assoc] using (C.add V).neg
  exact D
#print axioms original_IR_limit
end AdS5CFT4.Localization.DefectTransverseDimReg
