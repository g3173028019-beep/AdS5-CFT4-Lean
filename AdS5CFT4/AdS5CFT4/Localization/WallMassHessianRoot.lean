import Mathlib
/-! Exact analytic curvature at a coincident real mass of the regularized
hyperbolic root. In particular no differentiation of a singular quotient. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.WallMassHessian
def root:ℝ→ℝ:=dslope sinh 0
def response(x:ℝ):ℝ:=log (root x)
theorem root_analytic (x:ℝ):AnalyticAt ℝ root x := by
  unfold root; exact (show AnalyticAt ℝ sinh x by fun_prop).dslope 0
theorem root_zero:root 0=1 := by simp [root,dslope_same]
theorem root_pos (x:ℝ):0<root x:=by
  by_cases H:x=0
  · simp [H,root_zero]
  · have S:root x=sinh x/x:=by rw [root,dslope_of_ne _ H];simp [slope,div_eq_inv_mul]
    rw [S]
    rcases lt_or_gt_of_ne H with N|P
    · exact div_pos_of_neg_of_neg (sinh_neg_iff.mpr N) N
    · exact div_pos (sinh_pos_iff.mpr P) P
theorem root_derivative (k:ℕ):
    iteratedDeriv k root 0/(k.factorial:ℝ)=iteratedDeriv (k+1) sinh 0/((k+1).factorial:ℝ):=by
  have H : AnalyticAt ℝ sinh 0:=by fun_prop
  have E := H.hasFPowerSeriesAt.dslope_fslope
  have J := (root_analytic 0).hasFPowerSeriesAt
  have K := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff k)
    (J.eq_formalMultilinearSeries E)
  simpa only [FormalMultilinearSeries.coeff_ofScalars,FormalMultilinearSeries.coeff_fslope] using K
theorem first:deriv root 0=0:=by
  have H:=root_derivative 1
  have J:iteratedDeriv 2 sinh=sinh:=by simpa using Real.iteratedDeriv_even_sinh 1
  norm_num [iteratedDeriv_one,J] at H
  exact H
theorem second:deriv (deriv root) 0=1/3:=by
  have H:=root_derivative 2
  have J:iteratedDeriv 3 sinh=cosh:=by simpa using Real.iteratedDeriv_odd_sinh 1
  have K:iteratedDeriv 2 root=deriv (deriv root):=by rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  norm_num [J,K] at H
  linarith
theorem response_deriv (x:ℝ):HasDerivAt response (deriv root x/root x) x:=by
  unfold response
  exact ((root_analytic x).differentiableAt.hasDerivAt.log (root_pos x).ne')
theorem curvature : HasDerivAt (deriv response) (1/3) 0 := by
  rw [show deriv response=fun x ↦ deriv root x/root x from funext (fun x ↦(response_deriv x).deriv)]
  have A := ((root_analytic 0).deriv.differentiableAt.hasDerivAt.fun_div
    (root_analytic 0).differentiableAt.hasDerivAt (root_pos 0).ne')
  simpa [root_zero,first,second] using A
#print axioms root_derivative
#print axioms curvature
end AdS5CFT4.Localization.WallMassHessian
