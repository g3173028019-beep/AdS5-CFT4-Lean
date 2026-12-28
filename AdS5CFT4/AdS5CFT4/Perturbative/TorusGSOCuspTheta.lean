import AdS5CFT4.Perturbative.TorusGSOModularT
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Actual cusp limits of the integer-charge theta3/4 sectors.
The same Gaussian bound works uniformly regardless of Re τ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex Filter Topology

def cuspBound(y:ℝ):ℝ:=2/(1-Real.exp (-Real.pi*y))*Real.exp (-Real.pi*y)

theorem cuspBound_zero:Tendsto cuspBound atTop (𝓝 0):=by
  have E:Tendsto (fun y:ℝ=>Real.exp (-Real.pi*y)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr Real.pi_pos)).mpr tendsto_id)
  have D: Tendsto (fun y:ℝ=>1-Real.exp (-Real.pi*y)) atTop (𝓝 1):=by
    simpa using E.const_sub 1
  unfold cuspBound
  simpa using (tendsto_const_nhds.div D (one_ne_zero:1≠(0:ℝ))).mul E

theorem theta3_cusp_bound {τ:ℂ}(h:0<τ.im):
    ‖theta3 τ-1‖≤cuspBound τ.im:=by
  rw [theta3_mathlib,←jacobiTheta_eq_jacobiTheta₂]
  exact norm_jacobiTheta_sub_one_le h

theorem theta4_cusp_bound {τ:ℂ}(h:0<τ.im):
    ‖theta4 τ-1‖≤cuspBound τ.im:=by
  rw [←theta3_T]
  have H:0<(τ+1).im:=by simpa using h
  simpa using theta3_cusp_bound H

theorem theta3_cusp {t:ℝ→ℂ}(h:∀y,(t y).im=y):
    Tendsto (fun y=>theta3 (t y)) atTop (𝓝 1):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ cuspBound_zero
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simpa [h y] using theta3_cusp_bound (show 0<(t y).im by rw [h];exact hy)

theorem theta4_cusp {t:ℝ→ℂ}(h:∀y,(t y).im=y):
    Tendsto (fun y=>theta4 (t y)) atTop (𝓝 1):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ cuspBound_zero
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simpa [h y] using theta4_cusp_bound (show 0<(t y).im by rw [h];exact hy)

#print axioms theta3_cusp
#print axioms theta4_cusp
end AdS5CFT4.Perturbative.GSO
