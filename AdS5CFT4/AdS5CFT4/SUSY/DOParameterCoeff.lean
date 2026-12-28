import AdS5CFT4.SUSY.MarginalSpinGauss
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Literal exchanged-weight derivatives of the existing
Dolan--Osborn Gauss coefficients. The chosen physical chamber
h>0 and h+s>0 avoids zeros of both Pochhammers; in particular
s≥0 includes the equal external weight scalar four-point.
The logarithmic derivative is independently derived from the
actual rising product, not assumed as a hypergeometric formula. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real BigOperators Finset MarginalDescendant

def inverseRiseSum(h:ℝ)(n:ℕ):ℝ:=∑k∈range n,(h+(k:ℝ))⁻¹

theorem actual_rise_parameter_derivative(h:ℝ)(hh:0<h)(n:ℕ):
    HasDerivAt (fun x=>rise x n) (rise h n*inverseRiseSum h n) h:=by
  induction n with
  | zero =>
    simpa [rise,inverseRiseSum] using hasDerivAt_const h (1:ℝ)
  | succ n ih =>
    have J:HasDerivAt (fun x:ℝ=>x+(n:ℝ)) 1 h:=(hasDerivAt_id h).add_const _
    convert ih.mul J using 1
    · funext x
      exact rise_succ x n
    · rw [rise_succ,inverseRiseSum,Finset.sum_range_succ]
      change rise h n*(h+(n:ℝ))*(inverseRiseSum h n+(h+(n:ℝ))⁻¹)=_
      field_simp [(show h+(n:ℝ)≠0 by positivity)]

def coeffParameterDerivative(h s:ℝ)(n:ℕ):ℝ:=
  2*coeff h s n*(inverseRiseSum (h+s) n-inverseRiseSum (2*h) n)

theorem actual_coeff_parameter_derivative(h s:ℝ)(hh:0<h)(hs:0<h+s)(n:ℕ):
    HasDerivAt (fun x=>coeff x s n) (coeffParameterDerivative h s n) h:=by
  have L:HasDerivAt (fun x=>rise (x+s) n) (rise (h+s) n*inverseRiseSum (h+s) n) h:=by
    have J:HasDerivAt (fun x:ℝ=>x+s) 1 h:=(hasDerivAt_id h).add_const s
    simpa only [mul_one,Function.comp_def] using
      (actual_rise_parameter_derivative (h+s) hs n).comp h J
  have R:HasDerivAt (fun x=>rise (2*x) n) (rise (2*h) n*inverseRiseSum (2*h) n*2) h:=by
    have J:HasDerivAt (fun x:ℝ=>2*x) 2 h:=by simpa using (hasDerivAt_id h).const_mul 2
    simpa only [Function.comp_def] using
      (actual_rise_parameter_derivative (2*h) (by positivity) n).comp h J
  have hz:rise (2*h) n≠0:=(rise_pos (by positivity) n).ne'
  have fn:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have J:HasDerivAt (fun x=>rise (x+s) n^2/(rise (2*x) n*(n.factorial:ℝ))) _ h:=
    (L.pow 2).div (R.mul_const _) (mul_ne_zero hz fn)
  unfold coeffParameterDerivative coeff
  convert J using 1
  simp only [Pi.pow_apply]
  field_simp [hz,fn]
  ring

#print axioms actual_rise_parameter_derivative
#print axioms actual_coeff_parameter_derivative
end AdS5CFT4.SUSY.MarginalSpin
