import AdS5CFT4.Localization.RankJumpShiftedMajor
import AdS5CFT4.Localization.MatrixStein
/-! Integrability of the exact finite-color positive shifted
matrix measure, with actual polynomial source domination. -/
noncomputable section
open Real Finset MeasureTheory MvPolynomial
open scoped ENNReal
namespace AdS5CFT4.Localization.RankJumpShifted
variable {N:ℕ}
theorem weyl_poly_integrable(p:MvPolynomial (Fin N) ℝ):
    Integrable (fun x:cartan N=>eval x p) (weylMeasure N):=by
  have M:Measurable (weylWeight:cartan N→ℝ):=by
    rw [show (weylWeight:cartan N→ℝ)=(fun x=>(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀'
    (f:=fun x:cartan N=>ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp M).aemeasurable (by simp)]
  apply (MatrixStein.integrableP (MatrixStein.z N*p)).congr
  filter_upwards with x
  change eval x (MatrixStein.z N*p)=(ENNReal.ofReal (weylWeight x)).toReal*eval x p
  rw [map_mul,MatrixStein.z_eval,ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _)]

theorem polynomial_measurable(p:MvPolynomial (Fin N) ℝ):Measurable (fun x:cartan N=>eval x p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q P Q=>simpa only [map_add] using P.fun_add Q
  | mul_X p i P=>simpa only [map_mul,eval_X] using P.fun_mul (measurable_pi_apply i)

theorem source_integrable(odd:Bool)(m:ℕ)(s:ℝ)(p:MvPolynomial (Fin N) ℝ):
    Integrable (fun x:cartan N=>matrixWeight odd m s x*eval x p) (weylMeasure N):=by
  have H:=weyl_poly_integrable (majorPoly odd m s*p)
  apply Integrable.mono' H.norm ((matrix_measurable odd m s).mul (polynomial_measurable p)).aestronglyMeasurable
  filter_upwards with x
  change ‖matrixWeight odd m s x*eval x p‖ ≤ ‖eval x (majorPoly odd m s*p)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,map_mul,abs_mul,abs_mul,
    abs_of_pos (matrix_pos odd m s x),abs_of_nonneg ((matrix_pos odd m s x).le.trans (matrix_bound odd m s x))]
  exact mul_le_mul_of_nonneg_right (matrix_bound odd m s x) (abs_nonneg _)

theorem weight_integrable(odd:Bool)(m:ℕ)(s:ℝ):
    Integrable (matrixWeight (N:=N) odd m s) (weylMeasure N):=by
  simpa using source_integrable odd m s (1:MvPolynomial (Fin N) ℝ)

def positivePartition(N:ℕ)(odd:Bool)(m:ℕ)(s:ℝ):ℝ:=
  ∫x:cartan N,matrixWeight odd m s x ∂weylMeasure N
theorem positive_partition(N:ℕ)(odd:Bool)(m:ℕ)(s:ℝ):0<positivePartition N odd m s:=by
  unfold positivePartition
  rw [integral_pos_iff_support_of_nonneg (fun x=>(matrix_pos odd m s x).le) (weight_integrable odd m s)]
  have H:Function.support (matrixWeight (N:=N) odd m s)=Set.univ:=by
    ext x;simp [Function.mem_support,(matrix_pos odd m s x).ne']
  rw [H]
  apply pos_iff_ne_zero.mpr
  apply Measure.measure_univ_ne_zero.mpr
  intro E
  have F:=MassLinear.measure_one N
  rw [E,integral_zero_measure] at F
  exact (partition_pos N).ne' F.symm

#print axioms source_integrable
#print axioms positive_partition
end AdS5CFT4.Localization.RankJumpShifted
