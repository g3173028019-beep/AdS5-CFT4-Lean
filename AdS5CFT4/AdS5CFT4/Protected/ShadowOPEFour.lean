import AdS5CFT4.Protected.ShadowScalarOPE

/-! Four-dimensional check in the interior of the actual
convergence window: a scalar dimension-three leg of a
three-point profile shadows to dimension one, with absolute
Euclidean integral coefficient 4π² for equal external weights.
This does not identify any interacting Δ=1 CFT operator. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory
open AdS5CFT4.Protected.Witten (E)
theorem shadow_three_equal_coeff(d:ℝ):shadowCoeff 4 d d 3=4*π^2:=by
  rw [scalar_shadow_gamma_equal]
  norm_num [Real.Gamma_one]
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num : (1/2:ℝ)≠0)]
  have H:Real.Gamma (1/2)≠0:=(Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [H]
  ring

theorem actual_four_shadow3(d:ℝ)(p q x:E 4)(hpq:p≠q)(hxp:x≠p)(hxq:x≠q):
    Integrable (shadowIntegrand d d 3 p q x) ∧
    (∫y,shadowIntegrand d d 3 p q x y)=4*π^2*three d d 1 p q x:=by
  constructor
  · exact actual_shadow_L1 d d 3 (by norm_num) (by norm_num) (by norm_num) p q x hpq hxp hxq
  · rw [actual_shadow_OPE d d 3 (by norm_num) (by norm_num) (by norm_num) p q x hpq hxp hxq,
      shadow_three_equal_coeff]
    norm_num
#print axioms shadow_three_equal_coeff
#print axioms actual_four_shadow3
end AdS5CFT4.Protected.Shadow
