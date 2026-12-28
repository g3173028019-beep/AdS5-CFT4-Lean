import AdS5CFT4.Localization.ClassicalRootSpectral
import AdS5CFT4.Localization.SelectedSpectralMass
import AdS5CFT4.Localization.MassStrongPlanar
/-! Independent fixed finite-rank strong limit of the original
zero-instanton B/C/D correlator. Both measured spectral densities
have finite mass, with true Gaussian base assigning no mass to
zero. The globally bounded actual Barnes J tends to 1/4 at growing
nonzero root. No extrapolation to complete instanton/S-dual limits. -/
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology NNReal
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassStrong MassLaplacianKernel SelectedJoint
lemma normal_nonzero(v:ℝ≥0)(V:v≠0):∀ᵐz:ℝ ∂gaussianReal 0 v,z≠0:=by
  apply ae_iff.2
  apply gaussianReal_absolutelyContinuous 0 V
  simp
lemma weighted_strong{μ:Measure ℝ}(N:∀ᵐz:ℝ ∂μ,z≠0)(w:ℝ→ℝ)
    (M:Measurable w)(I:Integrable w μ)(W:∀z,0≤w z){c:ℝ}(C:c≠0):
    Tendsto (fun s:ℝ↦∫z:ℝ,J (s*(c*z))*w z ∂μ) atTop
      (𝓝 ((1/4:ℝ)*(∫z:ℝ,w z ∂μ))):=by
  let D:=193+3*MassKernel.moment 3
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=(atTop:Filter ℝ))
    (F:=fun s:ℝ↦fun z:ℝ↦J (s*(c*z))*w z)
    (f:=fun z:ℝ↦(1/4)*w z)
    (fun z↦D*w z)
    (Filter.Eventually.of_forall (fun s↦((DGWThreeGap.J_measurable.comp (by fun_prop)).mul M).aestronglyMeasurable))
    ?_ (I.const_mul D) ?_
  · simpa only [integral_const_mul] using H
  · exact Filter.Eventually.of_forall (fun s↦Filter.Eventually.of_forall (fun z↦by
      rw [norm_eq_abs,abs_mul,abs_of_nonneg (W z)]
      exact mul_le_mul_of_nonneg_right (J_uniform_bound _) (W z)))
  · exact N.mono (fun z Z↦(scaled_gap_strong (mul_ne_zero C Z)).mul_const (w z))
theorem pair_strong(n k:ℕ):
    Tendsto (fun s:ℝ↦∫z:ℝ,test s z*(gapPoly (occ (n+2) k)).eval z ∂gaussianReal 0 2) atTop
      (𝓝 ((n+2:ℝ)*(n+1)/4)):=by
  let ν:=occ (n+2) k
  have H:=weighted_strong (normal_nonzero 2 (by norm_num)) (fun z↦(gapPoly ν).eval z)
    (gapPoly ν).continuous.measurable (gap_density_integrable ν) (gapPoly_nonneg ν) (by norm_num:(1:ℝ)≠0)
  rw [pair_mass n ν (occ_injective _ _)] at H
  convert H using 1
  · funext s
    simp [test,ν]
  · ring
theorem axis_strong(n k:ℕ)(K0:k≠0):
    Tendsto (fun s:ℝ↦∫z:ℝ,axisTest k s z*kernel (occ (n+2) k) z z ∂stdGaussian) atTop
      (𝓝 ((n+2:ℝ)/4)):=by
  let ν:=occ (n+2) k
  have H:=weighted_strong (normal_nonzero 1 (by norm_num)) (fun z↦kernel ν z z)
    (kernel_diag_meas ν) (kernel_diag_integrable ν) (kernel_diag_nonneg ν) (by exact_mod_cast K0:(k:ℝ)≠0)
  rw [one_mass n ν (occ_injective _ _)] at H
  convert H using 1
  · funext s
    simp_rw [axis_read]
    rfl
  · ring
theorem actual_fixed_rank_strong(n k:ℕ)(K:k≤2):
    Tendsto (G (n+2) k) atTop
      (𝓝 ((n+2:ℝ)*(n+1+(if k=0 then 0 else 1))/2)):=by
  rw [funext (G_spectral n k K)]
  by_cases K0:k=0
  · simp only [K0,if_true,add_zero]
    convert (pair_strong n 0).const_mul (2:ℝ) using 1 <;>ring
  · simp only [K0,if_false]
    convert ((pair_strong n k).const_mul (2:ℝ)).add ((axis_strong n k K0).const_mul (2:ℝ)) using 1 <;>ring
#print axioms actual_fixed_rank_strong
end AdS5CFT4.Localization.ClassicalRootMass
