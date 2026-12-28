import AdS5CFT4.Localization.RootBorelMass
import AdS5CFT4.Localization.RootBorelPhysical
import AdS5CFT4.Localization.RootBorelOddHermite
/-! Actual measured mass of both distinct classical root Borel cells.
The reciprocal mass uses the independent pair/one-point normalization;
the ordinary axis mass additionally uses the exact odd Hermite inverse
square moment, not a conjectured modular inversion. -/
noncomputable section
open Real Finset Polynomial MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace AdS5CFT4.Localization.RootBorel
open AdS5CFT4.Localization ClassicalRootMass SelectedJoint

lemma axis_law:stdGaussian.map (fun x:ℝ↦sqrt 2*x)=gaussianReal 0 2:=by
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  exact sq_sqrt (by norm_num)
theorem pair_reciprocal(n k:ℕ):
    (∫t in Ioi (0:ℝ),B (pairP n k) t/t)=(n+2:ℝ)*(n+1)/4:=by
  rw [reciprocal _ (pair_even' n k)]
  unfold pairP
  rw [pair_mass n _ (occ_injective _ _)]
  ring
theorem axis_reciprocal(n k:ℕ):(∫t in Ioi (0:ℝ),B (axisP n k) t/t)=(n+2:ℝ)/4:=by
  rw [reciprocal _ (axis_even' n k),←axis_law,integral_map (by fun_prop) (axisP n k).continuous.measurable.aestronglyMeasurable]
  simp_rw [axis_read',show ∀x:ℝ,sqrt 2*x/sqrt 2=x by intro x;field_simp [(sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne']]
  rw [one_mass n _ (occ_injective _ _)]
  ring

lemma orbital_invsq_L1(j:ℕ):
    Integrable (fun x:ℝ↦x⁻¹^2*((hermiteR (2*j+1)).eval x)^2) stdGaussian:=by
  have I:Integrable (fun x:ℝ↦((oddDiv j)^2).eval x) stdGaussian:=by
    simpa only [gaussianPoly,zero_mul,exp_zero,mul_one] using (integrable_gaussianPoly ((oddDiv j)^2) 0)
  apply I.congr
  filter_upwards [normal_nonzero 1 (by norm_num)] with x X0
  rw [←odd_exact,eval_mul,eval_X,eval_pow,mul_pow]
  field_simp [X0]
lemma odd_occ(n k:ℕ)(K:k≠0)(i:Fin (n+2)):occ (n+2) k i=2*(i:ℕ)+1:=by
  simp [occ,OrientifoldWilson.chosen,OrientifoldHermiteParity.occupation,parity,K]
theorem axis_inverse_mass(n k:ℕ)(K:k≠0):
    (∫z:ℝ,z⁻¹^2*(axisP n k).eval z ∂gaussianReal 0 2)=(n+2:ℝ)/2:=by
  have M:Measurable (fun z:ℝ↦z⁻¹^2*(axisP n k).eval z):=by fun_prop
  rw [←axis_law,integral_map (by fun_prop) M.aestronglyMeasurable]
  have E(x:ℝ):(sqrt 2*x)⁻¹^2*(axisP n k).eval (sqrt 2*x)=
      (1/2)*∑i:Fin (n+2),(x⁻¹^2*((hermiteR (2*(i:ℕ)+1)).eval x)^2)/((2*(i:ℕ)+1).factorial:ℝ):=by
    rw [axis_read',show sqrt 2*x/sqrt 2=x by field_simp [(sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne'],mul_inv,mul_pow,inv_pow,sq_sqrt (by norm_num),SelectedJoint.kernel]
    simp_rw [SelectedJoint.term,odd_occ n k K,mul_sum]
    apply sum_congr rfl;intro i _;ring
  simp_rw [E]
  rw [integral_const_mul,integral_finsetSum univ (fun (i:Fin (n+2)) _↦(orbital_invsq_L1 (i:ℕ)).div_const ((2*(i:ℕ)+1).factorial:ℝ))]
  simp_rw [integral_div,actual_inverse]
  have R(i:Fin (n+2)):((2*(i:ℕ)+1).factorial:ℝ)/((2*(i:ℕ)+1).factorial:ℝ)=1:=div_self (by positivity)
  simp_rw [R]
  simp <;> ring
theorem axis_ordinary(n k:ℕ)(K:k≠0):(∫t in Ioi (0:ℝ),B (axisP n k) t)=(n+2:ℝ)/4:=by
  rw [ordinary _ (axis_even' n k) (axis_zero n k K),axis_inverse_mass n k K]
  ring
#print axioms pair_reciprocal
#print axioms axis_reciprocal
#print axioms axis_ordinary
end AdS5CFT4.Localization.RootBorel
