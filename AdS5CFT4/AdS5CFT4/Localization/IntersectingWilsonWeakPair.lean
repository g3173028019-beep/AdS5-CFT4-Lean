import AdS5CFT4.Localization.IntersectingWilsonLoop
/-! True weak-coupling limit of the actual reconnection source,
uniformly integrable in the physical face-separation variable.
The two successive dominated limits use the original Gaussian
and literal compact characteristic integral, not a termwise
weak expansion of an assumed contour series. -/
noncomputable section
open MeasureTheory Finset Real Set Filter
open scoped Matrix Matrix.Norms.Operator Topology Interval
namespace AdS5CFT4.Localization.IntersectingWilson
open SphereBridge AdS5CFT4.Protected.WickReal.Herm DGWGapGaussian
@[fun_prop] lemma g_matrix_cont{N m:ℕ}(f:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    Continuous (fun g:ℝ↦matrixBridge g f i z):=by
  apply continuous_matrix
  intro j k
  unfold matrixBridge material colourBridge
  split_ifs <;> fun_prop
lemma g_pair_cont(N:ℕ)(A h d:ℝ)(z:ColourState N 3):
    Continuous (fun g:ℝ↦wilsonPairReal g 1 1 (faces A h d) 1 2 z):=by
  have H:Continuous (fun g:ℝ↦(matrixWilson (matrixBridge g (faces A h d) 1 z)).re):=
     Complex.continuous_re.comp (matrix_wilson_cont.comp (g_matrix_cont _ 1 z))
  have K:Continuous (fun g:ℝ↦(matrixWilson (matrixBridge g (faces A h d) 2 z)).re):=
     Complex.continuous_re.comp (matrix_wilson_cont.comp (g_matrix_cont _ 2 z))
  simp only [wilsonPairReal,sourceMatrix,Complex.ofReal_one,one_smul]
  exact H.mul K
lemma matrix_zero_g{N m:ℕ}(f:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    matrixBridge 0 f i z=0:=by
  ext j k
  unfold matrixBridge material
  simp
lemma pair_zero(N:ℕ)[NeZero N](A h d:ℝ):pair N A h 0 d=1:=by
  unfold pair wilsonPairReal sourceMatrix
  simp only [matrix_zero_g,smul_zero,matrixWilson,NormedSpace.exp_zero,Matrix.trace_one,
    Fintype.card_fin,Complex.natCast_re]
  rw [integral_const]
  have N0:(N:ℝ)≠0:=by exact_mod_cast NeZero.ne N
  have E:colourMeasure N 3 Set.univ=1:=by unfold colourMeasure gaussianCartan;simp
  rw [Measure.real,E]
  simp [←pow_two,N0]
lemma major_mono(N:ℕ){g:ℝ}(G:|g|≤1)(z:ColourState N 3):
    major N g z≤major N 1 z:=by
  unfold major
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold incrementBound
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro j _
  change 2*sqrt (N:ℝ)*|g| * |z e j|≤2*sqrt (N:ℝ)*|(1:ℝ)| * |z e j|
  rw [abs_one,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity:0≤2*sqrt (N:ℝ)) G) (abs_nonneg _)
lemma pair_uniform(N:ℕ)[NeZero N]{A h g d:ℝ}(A0:0<A)(D:0≤d)(E:d≤maxSeparate A h)(G:|g|≤1):
    ‖pair N A h g d‖≤(∫z:ColourState N 3,major N 1 z ∂colourMeasure N 3)/(N:ℝ)^2:=by
  unfold pair
  rw [norm_div,Real.norm_of_nonneg (by positivity:(0:ℝ)≤(N:ℝ)^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact norm_integral_le_of_norm_le (major_integrable N 1)
    (Eventually.of_forall fun z↦(pair_dominating N A0 D E z).trans (major_mono N G z))

theorem actual_pair_limit(N:ℕ)[NeZero N]{A h d:ℝ}(A0:0<A)(D:0≤d)(E:d≤maxSeparate A h):
    Tendsto (fun g:ℝ↦pair N A h g d) (𝓝 0) (𝓝 1):=by
  rw [←pair_zero N A h d]
  apply ContinuousAt.tendsto
  unfold pair
  apply ContinuousAt.div_const
  apply continuousAt_of_dominated (bound:=major N 1)
  · exact Eventually.of_forall fun g↦(by
      have C:Continuous (wilsonPairReal (N:=N) g 1 1 (faces A h d) 1 2):=by unfold wilsonPairReal;fun_prop
      exact C.aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with g G
    exact Eventually.of_forall (fun z↦(pair_dominating N A0 D E z).trans (major_mono N (abs_le.mpr G) z))
  · exact major_integrable N 1
  · exact Eventually.of_forall (fun z↦(g_pair_cont N A h d z).continuousAt)
theorem true_primitive_limit(N:ℕ)[NeZero N]{A h d:ℝ}(A0:0<A)(D:0≤d)(E:d≤maxSeparate A h):
    Tendsto (fun g:ℝ↦∫s in 0..d,pair N A h g s) (𝓝 0) (𝓝 d):=by
  have H:=intervalIntegral.tendsto_integral_filter_of_dominated_convergence (a:=0) (b:=d) (μ:=volume)
    (F:=fun g s↦pair N A h g s) (f:=fun _↦(1:ℝ))
    (bound:=fun _↦(∫z:ColourState N 3,major N 1 z ∂colourMeasure N 3)/(N:ℝ)^2)
    (Eventually.of_forall fun g↦(by
      apply ContinuousOn.aestronglyMeasurable
      · exact ((moving_pair_continuous N (g:=g) A0).mono (by rw [uIoc_of_le D];intro s S;exact ⟨S.1.le,S.2.trans E⟩))
      · exact measurableSet_uIoc))
    (by
      filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with g G
      apply Eventually.of_forall
      intro s S
      rw [uIoc_of_le D] at S
      exact pair_uniform N A0 S.1.le (S.2.trans E) (abs_le.mpr G))
    intervalIntegrable_const
    (Eventually.of_forall fun s S↦by
      rw [uIoc_of_le D] at S
      exact actual_pair_limit N A0 S.1.le (S.2.trans E))
  simpa [intervalIntegral.integral_const] using H
#print axioms actual_pair_limit
#print axioms true_primitive_limit
end AdS5CFT4.Localization.IntersectingWilson
