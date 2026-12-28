import AdS5CFT4.Localization.AnisotropicWilsonPolynomial
import Mathlib.Topology.Algebra.Order.Polynomial
/-! Real fixed-rank large-source asymptotics for an arbitrary actual
Cartan exponential. Polynomial factors contribute zero to log/t²;
no large-rank continuum saddle or classical probe approximation. -/
open Real Polynomial Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnisotropicWilson

theorem polynomial_log_subquadratic(p:ℝ[X])(P:p≠0):
    Tendsto (fun t:ℝ↦log (p.eval t)/t^2) atTop (𝓝 0):=by
  have K:p.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr P
  have L:=p.tendsTo_atTop_div_nhds_one P
  have R: Tendsto (fun t:ℝ↦log (p.eval t/(p.leadingCoeff*t^p.natDegree))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,log_one] using (continuousAt_log one_ne_zero).tendsto.comp L
  have I:Tendsto (fun t:ℝ↦(t^2)⁻¹) atTop (𝓝 0):=by
    simpa only [inv_pow,zero_pow (by norm_num:2≠0)] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have A:=I.const_mul (log p.leadingCoeff)
  have B:=((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul (p.natDegree:ℝ)
  have C:=R.mul I
  have Z:=A.add (B.add C)
  simp only [mul_zero,add_zero] at Z
  apply Z.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),p.eventually_atTop_not_isRoot P] with t T E
  have V:p.eval t≠0:=E
  have D:p.leadingCoeff*t^p.natDegree≠0:=mul_ne_zero K (pow_ne_zero _ T.ne')
  rw [show p.eval t=(p.leadingCoeff*t^p.natDegree)*(p.eval t/(p.leadingCoeff*t^p.natDegree)) by field_simp [D],
    log_mul D (div_ne_zero V D),log_mul K (pow_ne_zero _ T.ne'),log_pow]
  simp only [id_eq]
  field_simp [T.ne'] <;> ring

theorem source_slope{N:ℕ}(h:cartan N):
    Tendsto (fun t:ℝ↦log (sourceIntegral (scaled h t))/t^2) atTop (𝓝 (lengthSq h/2)):=by
  have A:=(polynomial_log_subquadratic (sourcePoly h) (poly_ne_zero h))
  have B:=(tendsto_const_nhds (x:=lengthSq h/2)).add A
  simp only [add_zero] at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
  rw [source_poly_exact,log_mul (exp_ne_zero _) (poly_positive h t).ne',log_exp]
  field_simp [T.ne'] <;> ring

#print axioms polynomial_log_subquadratic
#print axioms source_slope
end AdS5CFT4.Localization.AnisotropicWilson
