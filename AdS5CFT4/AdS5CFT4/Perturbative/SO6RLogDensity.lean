import AdS5CFT4.Perturbative.SO6RMatrix
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Basic
/-! # Actual logarithmic two-site derivative of the SO(6) vector R.
Compute the literal polynomial derivative at zero, rather than
postulating a derivative or invoking the smaller holomorphic XXX
subsector. R(0)=2P and its derivative gives the full trace-retaining
scalar Hamiltonian, up to the same identity fixed by protection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6R
open Finset Polynomial
def polyLift (f:Pair ℂ):Pair (Polynomial ℂ):=fun a b=>Polynomial.C (f a b)
def rDerivative (f:Pair ℂ) (a b:F):ℂ:=((R (Polynomial.X:Polynomial ℂ) (polyLift f) a b).derivative).eval 0
theorem trace_lift (f:Pair ℂ) (a b:F):traceOp (polyLift f) a b=Polynomial.C (traceOp f a b):=by
  by_cases H:a=b
  · simp [traceOp,H,tr,polyLift,map_sum]
  · simp [traceOp,H]
theorem pair_deriv (f:Pair ℂ) (a b:F):rDerivative f a b=2*f a b+f b a-traceOp f a b:=by
  unfold rDerivative
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
  rw [R,trace_lift]
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.mul_coeff_one,polyLift,
    Polynomial.coeff_X_zero,Polynomial.coeff_X_one,Polynomial.coeff_C_zero,Polynomial.coeff_C_succ,
    Polynomial.coeff_ofNat_zero,Polynomial.coeff_ofNat_succ]
  norm_num
theorem derivative_density (f:Pair ℂ) (a b:F):
    3*f a b-rDerivative f b a=2*f a b+traceOp f a b-2*f b a:=by
  rw [pair_deriv]
  unfold traceOp
  by_cases H:a=b
  · simp [H];ring
  · simp [H,Ne.symm H];ring
theorem actual_logarithmic_unscaled (f:Pair ℂ) (a b:F):
    3*f a b-R 0 (rDerivative f) a b/2=
      2*f a b+traceOp f a b-2*f b a:=by
  rw [show R 0 (rDerivative f) a b=2*rDerivative f b a by simp [R]]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ)≠0)]
  exact derivative_density f a b
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.actual_logarithmic_unscaled
