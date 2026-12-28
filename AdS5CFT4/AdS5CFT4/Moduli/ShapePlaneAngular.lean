import AdS5CFT4.Moduli.ShapePlaneMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
/-! Actual angular tensors of a planar perturbation with arbitrary
momentum vector, using rotation of the real unit normal. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Set Filter MeasureTheory
open scoped Topology
def proj2(a b θ:ℝ):ℝ:=a*cos θ+b*sin θ
def rot2(a b θ:ℝ):ℝ:=-a*sin θ+b*cos θ
private theorem pd(a b θ:ℝ):HasDerivAt (proj2 a b) (rot2 a b θ) θ:=by
  apply (((hasDerivAt_cos θ).const_mul a).add ((hasDerivAt_sin θ).const_mul b)).congr_deriv
  simp [rot2] <;>ring
private theorem rd(a b θ:ℝ):HasDerivAt (rot2 a b) (-proj2 a b θ) θ:=by
  apply (((hasDerivAt_sin θ).const_mul (-a)).add ((hasDerivAt_cos θ).const_mul b)).congr_deriv
  simp [proj2];ring
theorem orthogonal2(a b θ:ℝ):proj2 a b θ^2+rot2 a b θ^2=a^2+b^2:=by
  simp only [proj2,rot2];linear_combination (a^2+b^2)*(cos_sq_add_sin_sq θ)
private def p2(a b θ:ℝ):ℝ:=((a^2+b^2)*θ-proj2 a b θ*rot2 a b θ)/2
private def p4(a b θ:ℝ):ℝ:=(3*(a^2+b^2)*p2 a b θ-proj2 a b θ^3*rot2 a b θ)/4
private theorem d2(a b θ:ℝ):HasDerivAt (p2 a b) (proj2 a b θ^2) θ:=by
  apply ((((hasDerivAt_id θ).const_mul (a^2+b^2)).sub ((pd a b θ).mul (rd a b θ))).div_const 2).congr_deriv
  linarith only [orthogonal2 a b θ]
private theorem d4(a b θ:ℝ):HasDerivAt (p4 a b) (proj2 a b θ^4) θ:=by
  apply ((((d2 a b θ).const_mul (3*(a^2+b^2))).sub (((pd a b θ).pow 3).mul (rd a b θ))).div_const 4).congr_deriv
  norm_num;linear_combination -(3/4)*proj2 a b θ^2*(orthogonal2 a b θ)
theorem angular_pair (a b:ℝ):
    (∫θ in Ioo (-π) π,proj2 a b θ^2)=π*(a^2+b^2) ∧
    (∫θ in Ioo (-π) π,proj2 a b θ^4)=(3/4)*π*(a^2+b^2)^2:=by
  have cp:Continuous (proj2 a b):=by unfold proj2;fun_prop
  rw [setIntegral_congr_set (f:=fun θ=>proj2 a b θ^2) Ioo_ae_eq_Ioc,setIntegral_congr_set (f:=fun θ=>proj2 a b θ^4) Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le (by linarith [pi_pos]:-π≤π),←intervalIntegral.integral_of_le (by linarith [pi_pos]:-π≤π),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>d2 a b θ) ((cp.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>d4 a b θ) ((cp.pow 4).intervalIntegrable _ _)]
  constructor <;> simp [p4,p2,proj2,rot2] <;>ring
theorem global_cos_jet (x:ℝ):|cos x-(1-x^2/2+x^4/24)|≤x^6/720:=by
  by_cases e:x=0
  · subst x;norm_num
  have low:=Real.sum_lt_cos (x:=x) e (n:=4) (by decide) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at low
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one_sub_sq_div_two_add_pow_four x))]
  linarith
theorem bounded_projection (a b θ:ℝ):|proj2 a b θ|≤|a|+|b|:=by
  calc |proj2 a b θ|≤|a*cos θ|+|b*sin θ|:=abs_add_le _ _
       _≤_:=by
         rw [abs_mul,abs_mul]
         exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
           (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
#print axioms angular_pair
#print axioms global_cos_jet
end AdS5CFT4.Moduli.Shape
