import AdS5CFT4.Localization.MassStrongLogMeasure
/-! Genuine Weyl first and second moment limits after subtracting
the common deterministic log(scale) curvature. The variance is
therefore calculated by actual L²-dominated limits; it cannot be
inferred from the original uncentered common divergent mean. -/
noncomputable section
open Real Filter Set MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassStrongCurvature
variable {N:ℕ}

theorem relative_bound(s:ℝ){x:cartan N}(H:Function.Injective x):
    |centeredInsertion s x|≤1+varianceMajor x:=by
  have B:=rel_square_bound s H
  have P:=sq_nonneg (|centeredInsertion s x|-1)
  rw [sub_sq,sq_abs] at P
  linarith [abs_nonneg (centeredInsertion s x)]

theorem relative_integrable(N:ℕ)(s:ℝ):Integrable (centeredInsertion (N:=N) s) (weylMeasure N):=by
  apply Integrable.mono' ((mass_constant_integrable N 1).add (varianceMajor_integrable N))
    (relative_measurable s).aestronglyMeasurable
  filter_upwards [regular_weyl N] with x H
  exact relative_bound s H
theorem relative_square_integrable(N:ℕ)(s:ℝ):
    Integrable (fun x:cartan N=>centeredInsertion s x^2) (weylMeasure N):=by
  apply Integrable.mono' (varianceMajor_integrable N)
    ((relative_measurable s).pow_const 2).aestronglyMeasurable
  filter_upwards [regular_weyl N] with x H
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact rel_square_bound s H

theorem relative_mean_limit(N:ℕ):
    Tendsto (fun s:ℝ=>∫x:cartan N,centeredInsertion s x ∂weylMeasure N) atTop
      (𝓝 (∫x:cartan N,logInsertion x ∂weylMeasure N)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N=>1+varianceMajor x)
  · exact Eventually.of_forall (fun s=>(relative_measurable s).aestronglyMeasurable)
  · exact Eventually.of_forall (fun s=>(regular_weyl N).mono (fun x H=>relative_bound s H))
  · exact (mass_constant_integrable N 1).add (varianceMajor_integrable N)
  · exact rel_ae_limit N

theorem relative_square_limit(N:ℕ):
    Tendsto (fun s:ℝ=>∫x:cartan N,centeredInsertion s x ^2 ∂weylMeasure N) atTop
      (𝓝 (∫x:cartan N,logInsertion x ^2 ∂weylMeasure N)):=by
  apply tendsto_integral_filter_of_dominated_convergence (varianceMajor (N:=N))
  · exact Eventually.of_forall (fun s=>((relative_measurable s).pow_const 2).aestronglyMeasurable)
  · exact Eventually.of_forall (fun s=>(regular_weyl N).mono (fun x H=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact rel_square_bound s H))
  · exact varianceMajor_integrable N
  · exact (rel_ae_limit N).mono (fun x H=>H.pow 2)

def normVariance(N:ℕ)(f:cartan N→ℝ):ℝ:=
  (∫x,f x ^2 ∂weylMeasure N)/partition N-
    ((∫x,f x ∂weylMeasure N)/partition N)^2

theorem centered_variance_limit(N:ℕ):
    Tendsto (fun s:ℝ=>normVariance N (centeredInsertion s)) atTop
      (𝓝 (normVariance N (logInsertion (N:=N)))):=by
  unfold normVariance
  exact ((relative_square_limit N).div_const _).sub (((relative_mean_limit N).div_const _).pow 2)

#print axioms relative_mean_limit
#print axioms relative_square_limit
#print axioms centered_variance_limit
end AdS5CFT4.Localization.MassStrongCurvature
