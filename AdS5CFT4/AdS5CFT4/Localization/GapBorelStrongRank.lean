import AdS5CFT4.Localization.GapBorelMassExact
import AdS5CFT4.Localization.MassStrongPlanar
/-! # Independent fixed-rank strong limit of the perturbative Gaussian response
The actual Barnes/Matsubara sum is uniformly bounded at every
real argument and tends to 1/4 at nonzero growing gap. The true
finite-rank Gaussian gap marginal has no atom at zero and finite
mass N(N−1). Dominated convergence gives an independent strong
limit, equal to the exact mass of the directly generated Borel
kernel. This concerns the perturbative Gaussian sector only,
not the complete finite-coupling instanton or S-dual response.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace AdS5CFT4.Localization.GapBorel
open MassKernel MassLaplacianKernel JointHermite MassStrong

theorem gap_int(n:ℕ):Integrable (gapWeight n) (gaussianReal 0 2):=by
  change Integrable (fun z:ℝ↦(gapPolynomial (n+2)).eval z) (gaussianReal 0 2)
  simpa only [one_mul] using gap_integrable n (fun _↦1) measurable_const
    (by norm_num:0 ≤ (1:ℝ)) (fun z↦by simp;positivity)

theorem fixed_rank_strong(n:ℕ):
    Tendsto (measuredJ n) atTop (𝓝 ((n+2:ℝ)*(n+1)/4)):=by
  let C:=193+3*MassKernel.moment 3
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=gaussianReal 0 2) (l:=(atTop:Filter ℝ))
    (F:=fun s:ℝ↦fun z:ℝ↦J (s*z)*gapWeight n z)
    (f:=fun z:ℝ↦(1/4)*gapWeight n z)
    (fun z↦C*gapWeight n z)
    (Filter.Eventually.of_forall (fun s↦((J_continuous.comp (by fun_prop)).measurable.mul
      (gapPolynomial (n+2)).continuous.measurable).aestronglyMeasurable))
    ?_ ((gap_int n).const_mul C) ?_
  · have E:(∫z:ℝ,(1/4)*gapWeight n z ∂gaussianReal 0 2)=(n+2:ℝ)*(n+1)/4:=by
      rw [integral_const_mul]
      have M:=gap_mass n
      simp only [gapMoment,pow_zero,one_mul] at M
      rw [M];ring
    rw [E] at H
    have F(s:ℝ):(∫z:ℝ,J (s*z)*gapWeight n z ∂gaussianReal 0 2)=measuredJ n s:=
      (actual_mass_gap n s).symm
    simp_rw [F] at H
    exact H
  · exact Filter.Eventually.of_forall (fun s↦Filter.Eventually.of_forall (fun z↦by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gap_weight_form_nonnegative n z)]
      exact mul_le_mul_of_nonneg_right (J_uniform_bound _) (gap_weight_form_nonnegative n z)))
  · exact InverseGap.gaussian_nonzero.mono (fun z H↦(scaled_gap_strong H).mul_const (gapWeight n z))

theorem strong_equals_generated_mass(n:ℕ):
    Tendsto (measuredJ n) atTop (𝓝 (∫t in Set.Ioi (0:ℝ),generatedB n t)):=by
  rw [generated_mass_exact]
  exact fixed_rank_strong n
#print axioms fixed_rank_strong
#print axioms strong_equals_generated_mass
end AdS5CFT4.Localization.GapBorel
