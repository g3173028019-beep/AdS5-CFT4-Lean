import Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-! The actual angular two-loop coefficient in 1510.02098 Eq.(3.87).
After dividing by φ² its convergent Fourier sum is a true mesh sum
of the derivative of −sinc². No small-angle termwise expansion
of a nonuniform trigonometric harmonic sum is used. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureAngle

def primitive (t:ℝ):ℝ:=-(sinc t)^2
def shape (t:ℝ):ℝ:=(1-cos (2*t)-t*sin (2*t))/t^3
def slope (t:ℝ):ℝ:=(4*t*sin (2*t)-2*t^2*cos (2*t)-3*(1-cos (2*t)))/t^4

lemma primitive_cont:Continuous primitive:=continuous_sinc.pow 2 |>.neg
lemma primitive_zero:primitive 0= -1:=by simp [primitive]
lemma primitive_deriv {t:ℝ}(T:t≠0):HasDerivAt primitive (shape t) t:=by
  have E:(fun s:ℝ=>primitive s)=ᶠ[𝓝 t] fun s=>-((1-cos (2*s))/(2*s^2)):=by
    filter_upwards [isOpen_ne.mem_nhds T] with s S
    unfold primitive
    rw [sinc_of_ne_zero S,cos_two_mul]
    field_simp [S]
    nlinarith [sin_sq_add_cos_sq s]
  have D:=((hasDerivAt_id' t).const_mul 2).cos
  have Q:=((hasDerivAt_const t (1:ℝ)).sub D).div
      (((hasDerivAt_id' t).pow 2).const_mul 2) (by dsimp;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T))
  apply (Q.neg.congr_of_eventuallyEq E).congr_deriv
  -- The coefficient follows by direct quotient simplification.
  dsimp [shape]
  field_simp [T]
  ring

lemma shape_deriv {t:ℝ}(T:t≠0):HasDerivAt shape (slope t) t:=by
  have V:HasDerivAt (fun s:ℝ=>2*s) 2 t:=by simpa using (hasDerivAt_id' t).const_mul 2
  have N:=((hasDerivAt_const t (1:ℝ)).sub V.cos).sub ((hasDerivAt_id' t).mul V.sin)
  apply (N.div ((hasDerivAt_id' t).pow 3) (pow_ne_zero _ T)).congr_deriv
  unfold slope
  dsimp
  field_simp [T]
  ring

lemma primitive_tail:Tendsto primitive atTop (𝓝 0):=by
  have A:Tendsto (fun t:ℝ=>sinc t) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
    rw [Real.norm_eq_abs,sinc_of_ne_zero T.ne',abs_div,abs_of_pos T,inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) T.le
  change Tendsto (fun t:ℝ=>-(sinc t)^2) atTop (𝓝 0)
  convert (A.pow 2).neg using 1
  norm_num

#print axioms primitive_deriv
#print axioms shape_deriv
#print axioms primitive_tail
end AdS5CFT4.Localization.CurvatureAngle
