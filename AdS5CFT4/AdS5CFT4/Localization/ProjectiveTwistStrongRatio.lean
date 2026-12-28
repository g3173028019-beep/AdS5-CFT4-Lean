import AdS5CFT4.Localization.ProjectiveTwistStrong
import AdS5CFT4.Localization.DGWGapGaussian
/-! Common strong coefficient is an actual strictly positive integral,
so the ratio of raw conjugation-twisted partitions tends to one at
fixed n. This strips the original source's overall sector convention;
it is not a statement about additional theta phases. -/
noncomputable section
open Real Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.ProjectiveTwist
open ClassicalRootMass MassLinear BoundaryNeumann DGWGapGaussian
theorem absWeight_cont(n:ℕ):Continuous (absWeight (n:=n)):=by
  unfold absWeight;fun_prop
theorem absWeight_nn {n:ℕ}(x:cartan n):0≤absWeight x:=by
  unfold absWeight;exact prod_nonneg (fun _ _↦by positivity)
theorem absWeight_bound {n:ℕ}(x:cartan n):absWeight x≤(2+2/π)^n*exp (size x):=by
  apply le_of_tendsto (show Tendsto (fun σ:ℝ↦strongWeight σ false x) atTop (𝓝 (absWeight x)) by
    unfold strongWeight absWeight;exact tendsto_finsetProd _ (fun i _↦strong_limit false (x i)))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with σ S
  exact strongWeight_bound S false x
theorem absWeightI (n:ℕ):Integrable (absWeight (n:=n)) (rootMeasure n 0):=by
  apply (strong_capI n).mono' (absWeight_cont n).aestronglyMeasurable
  apply ae_of_all;intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (absWeight_nn x)]
  exact absWeight_bound x
theorem coordinate_nezero {n:ℕ}(i:Fin n):∀ᵐx:cartan n ∂gaussianCartan n,x i≠0:=by
  have P:∀ᵐz:ℝ ∂stdGaussian,z≠0:=by
    apply ae_iff.2
    apply gaussianReal_absolutelyContinuous (0:ℝ) (by norm_num)
    simp
  rw [←(coordinate_law i).map_eq] at P
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable (measurableSet_singleton (0:ℝ)).compl).1 P
theorem absWeight_pos_ae(n:ℕ):∀ᵐx:cartan n ∂rootMeasure n 0,0<absWeight x:=by
  have A:∀ᵐx:cartan n ∂gaussianCartan n,∀i,x i≠0:=ae_all_iff.2 coordinate_nezero
  have W:rootMeasure n 0≪gaussianCartan n:=withDensity_absolutelyContinuous _ _
  have B:∀ᵐx:cartan n ∂rootMeasure n 0,∀i,x i≠0:=A.filter_mono W.ae_le
  apply B.mono
  intro x X
  unfold absWeight
  exact prod_pos (fun i _↦mul_pos (by norm_num) (abs_pos.mpr (X i)))
theorem common_pos(n:ℕ):0<(∫x:cartan n,absWeight x ∂rootMeasure n 0):=by
  apply (integral_pos_iff_support_of_nonneg absWeight_nn (absWeightI n)).mpr
  have A:Function.support (absWeight (n:=n))=ᵐ[rootMeasure n 0] univ:=
    (absWeight_pos_ae n).mono (fun x X↦by simp [Function.mem_support,X.ne'])
  rw [measure_congr A,Measure.measure_univ_pos]
  intro E
  have P:=part_pos n 0 (by decide)
  rw [←measure_mass,E,integral_zero_measure] at P
  exact (lt_irrefl _) P
theorem common_coeff_pos (n:ℕ):0<sqrtTwoPi^n*(∫x:cartan n,absWeight x ∂rootMeasure n 0):=
  mul_pos (pow_pos sqtpPos _) (common_pos n)
theorem strong_ratio(n:ℕ):
    Tendsto (fun σ:ℝ↦partition n σ false/partition n σ true) atTop (𝓝 1):=by
  have H:=(strong_original_limit n false).div (strong_original_limit n true) (common_coeff_pos n).ne'
  rw [div_self (common_coeff_pos n).ne'] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with σ S
  change (partition n σ false/σ^(2*n^2))/(partition n σ true/σ^(2*n^2))=_
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ S.ne')]
#print axioms strong_ratio
end AdS5CFT4.Localization.ProjectiveTwist
