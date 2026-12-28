import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! The original selected charge-one bulk-line BOE coefficient has an
independent all-coupling identity from an infinitesimal global R
rotation of the Wilson scalar polarization. The normalized field
insertion (physical norm 2B) and equality to the variation of the
Wilson expectation are the external Ward input. The kinematic
differentiation and actual integrated separated-point kernel are proved. -/
noncomputable section
open Real MeasureTheory Filter
namespace AdS5CFT4.Localization.UnequalDefect

def rotatedOne (j:ℕ)(a R c d h:ℝ):ℝ:=a*(c*cos h+d*sin h)^j/R^j
def singleLeg(j:ℕ)(b R:ℝ)(t:ℝ):ℝ:=b/(R^(j-1)*(R^2+t^2))

theorem actual_rotation (j:ℕ)(a R c d:ℝ):
    HasDerivAt (rotatedOne j a R c d) (a*(j:ℝ)*c^(j-1)*d/R^j) 0:=by
  have C:HasDerivAt (fun h:ℝ=> c*cos h) 0 0:=by simpa using (Real.hasDerivAt_cos 0).const_mul c
  have D:HasDerivAt (fun h:ℝ=> d*sin h) d 0:=by simpa using (Real.hasDerivAt_sin 0).const_mul d
  have E:HasDerivAt (fun h:ℝ=>c*cos h+d*sin h) d 0:=by
    convert C.add D using 1 <;> simp only [zero_add]
  have J:=((E.pow j).const_mul a).div_const (R^j)
  convert J using 1
  · rfl
  · simp only [cos_zero,sin_zero,mul_one,mul_zero,add_zero]
    ring

lemma line_cauchy_scale {R:ℝ}(P:0<R)(t:ℝ):
    (R^2+t^2)⁻¹=R⁻¹^2*(1+(R⁻¹*t)^2)⁻¹:=by
  field_simp [P.ne',show R^2+t^2≠0 by positivity]
  <;>ring

theorem actual_line_integrable {R:ℝ}(P:0<R):Integrable (fun t:ℝ=>(R^2+t^2)⁻¹) :=by
  exact (((integrable_inv_one_add_mul_sq (inv_ne_zero P.ne')).const_mul (R⁻¹^2))).congr
    (Eventually.of_forall fun t=>(line_cauchy_scale P t).symm)

theorem actual_line_integral {R:ℝ}(P:0<R):(∫t:ℝ,(R^2+t^2)⁻¹)=π/R:=by
  simp_rw [line_cauchy_scale P]
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr P)]
  field_simp [P.ne']

theorem actual_leg_integral (j:ℕ){R b:ℝ}(P:0<R)(J:0<j):
    (∫t:ℝ,singleLeg j b R t)=b*π/R^j:=by
  have A:∀t:ℝ,singleLeg j b R t=(b/R^(j-1))*(R^2+t^2)⁻¹:=by
    intro t;unfold singleLeg;rw [div_eq_mul_inv,mul_inv_rev];ring
  simp_rw [A,integral_const_mul,actual_line_integral P]
  have H:R^j=R^(j-1)*R:=by
    conv_lhs=> rw [←show j-1+1=j by omega,pow_succ]
  rw [H]
  field_simp [P.ne',pow_ne_zero _ P.ne'] <;> ring

theorem charge_one_identity (j:ℕ){R a b B:ℝ}(P:0<R)(J:0<j)(H:0<B)
    (W:HasDerivAt (rotatedOne j a R 1 1) (√(2*B)*(∫t:ℝ,singleLeg j b R t)) 0):
    b=(j:ℝ)*a/(π*√(2*B)):=by
  have K:=(actual_rotation j a R 1 1).unique W
  simp only [one_pow,mul_one,actual_leg_integral j P J] at K
  have S:√(2*B)≠0:=by positivity
  have D:(π*√(2*B))≠0:=mul_ne_zero pi_ne_zero S
  apply (eq_div_iff D).mpr
  have E: R^j≠0:=pow_ne_zero _ P.ne'
  field_simp [E] at K
  linear_combination -K

#print axioms actual_rotation
#print axioms actual_leg_integral
#print axioms charge_one_identity
end AdS5CFT4.Localization.UnequalDefect
