import AdS5CFT4.Localization.WilsonComplexFactorBound
/-! Product bound for the actual complex normalized Wilson polynomial
and its planar limit. -/
noncomputable section
open Complex Filter Finset Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

lemma norm_factor(n:ℕ)(w:ℂ):
    ‖value n w‖=‖(cp n).leadingCoeff‖*∏r∈rootSet n,‖w-r‖:=by
  unfold value
  rw [(IsAlgClosed.splits (cp n)).eval_eq_prod_roots,norm_mul]
  change ‖(cp n).leadingCoeff‖*‖(∏r∈rootSet n,(w-r))‖=_
  rw [norm_prod]

theorem finite_complex_bound(n:ℕ)(N:0 < n)(z:ℂ)(Z:‖z‖<radiusU n):
    ‖cScaled n ((-‖z‖:ℝ):ℂ)‖ ≤ ‖cScaled n z‖:=by
  unfold cScaled
  rw [norm_div,norm_div,norm_factor,norm_factor]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have E:(((-‖z‖:ℝ):ℂ)/((n:ℂ)+1))=(((-‖z‖/((n:ℝ)+1):ℝ):ℂ)):=by push_cast <;> rfl
  simp_rw [E]
  exact Finset.prod_le_prod₀ (s:=rootSet n) (fun r _=>norm_nonneg _) (fun r R=>factor_bound n N z Z R)

theorem planar_complex_bound(z:ℂ)(Z:‖z‖<firstRoot):
    besselRatio (-‖z‖)≤‖cBessel z‖:=by
  have H:=physical_planar_radius.eventually (lt_mem_nhds Z)
  have L:=((actual_complex_limit ((-‖z‖:ℝ):ℂ)).norm)
  rw [cBessel_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (first_root_below (norm_nonneg z) Z)] at L
  apply le_of_tendsto_of_tendsto L ((actual_complex_limit z).norm)
  filter_upwards [eventually_gt_atTop (0:ℕ),H] with n N A
  exact finite_complex_bound n N z A

theorem planar_inside_nonzero(z:ℂ)(Z:‖z‖<firstRoot):cBessel z≠0:=by
  intro E
  have H:=planar_complex_bound z Z
  rw [E,norm_zero] at H
  exact (not_le_of_gt (first_root_below (norm_nonneg z) Z)) H

theorem planar_boundary_zero:cBessel ((-firstRoot:ℝ):ℂ)=0:=by
  rw [cBessel_real,first_root_spec.2.2,Complex.ofReal_zero]

#print axioms finite_complex_bound
#print axioms planar_inside_nonzero
#print axioms planar_boundary_zero
end AdS5CFT4.Localization.WilsonZeros
