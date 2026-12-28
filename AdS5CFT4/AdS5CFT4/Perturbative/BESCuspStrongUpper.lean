import AdS5CFT4.Perturbative.BESPlateauHilbert
/-! Actual finite-g full BES cusp is of linear order at strong coupling.
The explicit Bessel plateau test saturates the residual to O(1/g)
using a real compact thermal trial, with thermally weighted square
norm O(g⁻³). No asymptotic ansatz for the solution is imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped ENNReal InnerProductSpace
theorem odd_inverse_norm(g:ℝ)(q:H):‖(DEquiv (opOdd g) (odd_positive g)).symm q‖≤‖q‖:=by
  let p: H:=(DEquiv (opOdd g) (odd_positive g)).symm q
  have C:=doubled_coercive (opOdd g) (odd_positive g) p
  rw [←coercive_apply (doubled (opOdd g)) (doubled_coercive (opOdd g) (odd_positive g)) p] at C
  change ‖p‖^2≤⟪DEquiv (opOdd g) (odd_positive g) p,p⟫_ℝ at C
  rw [show DEquiv (opOdd g) (odd_positive g) p=q from (DEquiv (opOdd g) (odd_positive g)).apply_symm_apply q] at C
  have A:=abs_real_inner_le_norm q p
  have B:=le_abs_self ⟪q,p⟫_ℝ
  change ‖p‖≤‖q‖
  by_cases P:p=0
  · simp [P]
  · have P0:=norm_pos_iff.mpr P
    apply (mul_le_mul_iff_right₀ P0).mp
    calc
      ‖p‖*‖p‖=‖p‖^2:=by ring
      _≤⟪q,p⟫_ℝ:=C
      _≤|⟪q,p⟫_ℝ|:=B
      _≤‖p‖*‖q‖:=by rw [mul_comm ‖p‖ ‖q‖];exact A

theorem odd_inverse_energy(g:ℝ)(q:H):
    ⟪(DEquiv (opOdd g) (odd_positive g)).symm q,q⟫_ℝ≤‖q‖^2:=by
  have A:=abs_real_inner_le_norm ((DEquiv (opOdd g) (odd_positive g)).symm q) q
  have B:=mul_le_mul_of_nonneg_right (odd_inverse_norm g q) ((show 0≤‖q‖ from norm_nonneg q))
  linarith [le_abs_self ⟪(DEquiv (opOdd g) (odd_positive g)).symm q,q⟫_ℝ]
theorem plateau_residual_bound {g:ℝ}(G:0 < g):
    (∫r,(1-4*g^2*evenMoment g (plateauH G) r)^2 ∂featureMeasure)≤2/(π^2*g^2):=by
  have Q:∀ᵐ r ∂featureMeasure,r∈Ioc (0:ℝ) 1:=by
    unfold featureMeasure
    apply (ae_withDensity_iff measurable_id.ennreal_ofReal).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r R _
    exact R
  have E:∀ᵐ r ∂featureMeasure,(1-4*g^2*evenMoment g (plateauH G) r)^2≤(2/(π*g))^2:=by
    filter_upwards [Q] with r R
    have A:=plateau_truncated_residual G (show |r|≤1 by rw [abs_of_pos R.1];exact R.2)
    rw [plateauH_moment G r,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) A 2
  have I:Integrable (fun r=>(1-4*g^2*evenMoment g (plateauH G) r)^2) featureMeasure:=by
    apply (integrable_const (μ:=featureMeasure) ((2/(π*g))^2)).mono'
      ((continuous_const.sub (continuous_const.mul (moment_cont g (plateauH G)))).pow 2).aestronglyMeasurable
    filter_upwards [E] with r R
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact R
  calc
    _≤∫r,(2/(π*g))^2*(1:ℝ) ∂featureMeasure:=by
      apply integral_mono_ae I (integrable_const _)
      filter_upwards [E] with r R
      change (1-4*g^2*evenMoment g (plateauH G) r)^2≤(2/(π*g))^2*1
      rwa [mul_one]
    _=_:=by rw [integral_const_mul,feature_one_integral];ring

theorem actual_strong_linear_upper {g:ℝ}(G:0 < g):
    cusp g≤32/π^2+4*exp 1*g*(∫x,plateau x^2 ∂positiveVolume):=by
  have V:=physical_variational_bound g (plateauH G)
  have I:=odd_inverse_energy g (plateauH G)
  have N:=plateauH_norm_bound G
  have R:=plateau_residual_bound G
  have T:trialEnergy g (plateauH G)≤2/(π^2*g^2)+
    exp 1/(4*g)*(∫x,plateau x^2 ∂positiveVolume):=by
    unfold trialEnergy
    have A:=mul_le_mul_of_nonneg_left I (show 0≤2*g^2 by positivity)
    have B:=mul_le_mul_of_nonneg_left N (show 0≤4*g^2 by positivity)
    have E:4*g^2*(exp 1/(16*g^3)*(∫x,plateau x^2 ∂positiveVolume))=
        exp 1/(4*g)*(∫x,plateau x^2 ∂positiveVolume):=by field_simp [G.ne'];ring
    rw [E] at B
    linarith only [A,B,R]
  have W:=mul_le_mul_of_nonneg_left T (show 0≤16*g^2 by positivity)
  have E:16*g^2*(2/(π^2*g^2)+exp 1/(4*g)*(∫x,plateau x^2 ∂positiveVolume))=
       32/π^2+4*exp 1*g*(∫x,plateau x^2 ∂positiveVolume):=by field_simp [G.ne',pi_ne_zero];ring
  rw [E] at W
  linarith [sq_nonneg ‖plateauH G-physicalH g‖,mul_nonneg (show 0≤32*g^4 by positivity)
    (sq_nonneg ‖plateauH G-physicalH g‖)]

theorem actual_strong_order {g:ℝ}(G:0 < g):
    12*π*g^2/(16*g+3*π)≤cusp g ∧
      cusp g≤32/π^2+4*exp 1*g*(∫x,plateau x^2 ∂positiveVolume):=
  ⟨actual_strong_linear_lower G,actual_strong_linear_upper G⟩
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_strong_order
