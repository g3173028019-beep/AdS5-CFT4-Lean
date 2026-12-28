import AdS5CFT4.Localization.IntersectingWilsonBridge
/-! True finite-rank reconnection source at all physical face sizes,
including vanishing middle face and collapsed outer/inner lobe.
A single literal product-Gaussian exponential dominates all
moving pair-measure integrands on the closed physical interval. -/
noncomputable section
open MeasureTheory Finset Real Set Filter
open scoped Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.IntersectingWilson
open SphereBridge AdS5CFT4.Protected.WickReal.Herm DGWGapGaussian

def major(N:ℕ)(g:ℝ)(z:ColourState N 3):ℝ:=
    (N:ℝ)^2*exp (incrementBound (fun _↦2*sqrt N*|g|) z)
lemma major_integrable(N:ℕ)(g:ℝ):Integrable (major N g) (colourMeasure N 3):=by
  unfold major
  exact (increment_exp_i (fun _↦2*sqrt N*|g|)).const_mul _
lemma pair_dominating(N:ℕ)[NeZero N]{A h g d:ℝ}(A0:0<A)
    (D:0≤d)(E:d≤maxSeparate A h)(z:ColourState N 3):
    ‖wilsonPairReal g 1 1 (faces A h d) 1 2 z‖≤major N g z:=by
  let f:=faces A h d
  have J:=matrix_pair_norm_bound (N:=N) g 1 1 f 1 2 z
  have B:incrementBound (amplitude (N:=N) g 1 f 1+amplitude (N:=N) g 1 f 2) z≤
      incrementBound (fun _↦2*sqrt N*|g|) z:=by
    unfold incrementBound
    apply sum_le_sum
    intro e _
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have H:=amplitude_bound A0 D E N g (i:=1) (by omega) j
    have K:=amplitude_bound A0 D E N g (i:=2) (by omega) j
    change amplitude (N:=N) g 1 f 1 j+amplitude (N:=N) g 1 f 2 j≤_
    linarith
  unfold major wilsonPairReal
  simp only [norm_mul,Real.norm_eq_abs]
  refine (mul_le_mul (wilson_re_bound _) (wilson_re_bound _) (abs_nonneg _) (by positivity)).trans ?_
  rw [show (N:ℝ)*exp ‖sourceMatrix g 1 f 1 z‖*((N:ℝ)*exp ‖sourceMatrix g 1 f 2 z‖)=
      (N:ℝ)^2*exp (‖sourceMatrix g 1 f 1 z‖+‖sourceMatrix g 1 f 2 z‖) by rw [exp_add];ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (J.trans B)) (by positivity)

theorem moving_pair_continuous(N:ℕ)[NeZero N]{A h g:ℝ}(A0:0<A):
    ContinuousOn (pair N A h g) (Icc 0 (maxSeparate A h)):=by
  unfold pair
  refine ContinuousOn.div_const ?_ _
  apply continuousOn_of_dominated (bound:=major N g)
  · intro d _
    have H:Continuous (wilsonPairReal (N:=N) g 1 1 (faces A h d) 1 2):=by unfold wilsonPairReal;fun_prop
    exact H.aestronglyMeasurable
  · intro d D
    exact Eventually.of_forall (pair_dominating N A0 D.1 D.2)
  · exact major_integrable N g
  · filter_upwards with z
    apply Continuous.continuousOn
    have H:Continuous (fun d:ℝ↦(matrixWilson (matrixBridge g (faces A h d) 1 z)).re):=
      Complex.continuous_re.comp (matrix_wilson_cont.comp (moving_matrix_cont A h g A0.ne' 1 z))
    have K:Continuous (fun d:ℝ↦(matrixWilson (matrixBridge g (faces A h d) 2 z)).re):=
      Complex.continuous_re.comp (matrix_wilson_cont.comp (moving_matrix_cont A h g A0.ne' 2 z))
    simp only [wilsonPairReal,sourceMatrix,Complex.ofReal_one,one_smul]
    exact H.mul K
#print axioms pair_dominating
#print axioms moving_pair_continuous
end AdS5CFT4.Localization.IntersectingWilson
