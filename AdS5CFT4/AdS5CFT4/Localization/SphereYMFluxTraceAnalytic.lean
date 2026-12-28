import AdS5CFT4.Localization.SpectralMoments
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
/-! # Actual Hermitian Weyl Fourier trace and entire Laguerre continuation
The continuation is a theorem about the *measured* exponential for all
complex arguments; it is not the replacement of a positive heat partition
by its physically different negative-width continuation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Complex Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.SphereYMHeat
def complexTrace (N : ℕ) (z : ℂ) : ℂ :=
  (∑ j : Fin N, complexMGF (fun x : cartan N ↦ x j) (weylMeasure N) z) /
    (N*(partition N:ℂ))
def exactTrace (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z^2/2) * (∑ k ∈ range N, (N.choose (k+1):ℂ)*(z^2)^k/k.factorial) / N
theorem original_weight_meas {N : ℕ} : Measurable (weylWeight (N:=N)) := by
  have H : Measurable (fun x : cartan N ↦ (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j-x i))^2) := by fun_prop
  convert H using 1
  funext x;exact weylWeight_differences x
theorem coord_expSet {N : ℕ} (j : Fin N) :
    integrableExpSet (fun x : cartan N ↦ x j) (weylMeasure N)=univ := by
  ext t
  simp only [integrableExpSet,mem_ofPred_eq,mem_univ,iff_true,weylMeasure]
  rw [integrable_withDensity_iff_integrable_smul₀' (f := fun x : cartan N ↦ ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp original_weight_meas).aemeasurable (by simp)]
  have H := integrable_sourceWeight (singleSource j t)
  refine H.congr (Eventually.of_forall (fun x ↦ ?_))
  simp only [sourceWeight_single,smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _)]
theorem complexTrace_entire (N : ℕ) : AnalyticOnNhd ℂ (complexTrace N) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z _
  apply DifferentiableAt.differentiableWithinAt
  unfold complexTrace
  apply DifferentiableAt.div_const
  have H (j : Fin N) : DifferentiableAt ℂ (complexMGF (fun x : cartan N ↦ x j) (weylMeasure N)) z :=
    (hasDerivAt_complexMGF (by rw [coord_expSet];simp)).differentiableAt
  convert DifferentiableAt.sum (u:=univ) (fun j _ ↦ H j) using 1
  funext x; rw [Finset.sum_apply]
theorem exactTrace_entire (N : ℕ) : AnalyticOnNhd ℂ (exactTrace N) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  unfold exactTrace
  fun_prop
theorem trace_real (N : ℕ) (t : ℝ) : complexTrace N t=exactTrace N t := by
  have E (j : Fin N) : complexMGF (fun x : cartan N ↦ x j) (weylMeasure N) (t:ℂ)=
      (sourceIntegral (singleSource j t):ℂ) := by
    rw [complexMGF_ofReal,mgf,integral_weylMeasure,sourceIntegral]
    simp only [sourceWeight_single]
  unfold complexTrace exactTrace
  simp_rw [E]
  have R : (∑ j : Fin N, (sourceIntegral (singleSource j t):ℂ))/(N*(partition N:ℂ)) =
      (wilson N t:ℂ) := by
    unfold wilson;push_cast;ring
  rw [R,wilson_associated,associatedAtNeg]
  push_cast
  rfl
theorem trace_entire_identity (N : ℕ) : complexTrace N=exactTrace N := by
  have T : Tendsto ((↑):ℝ→ℂ) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · rw [←Complex.ofReal_zero]
      exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact (complexTrace_entire N).eq_of_frequently_eq (exactTrace_entire N)
    (T.frequently (Frequently.of_forall (trace_real N)))
theorem measured_fourier (N : ℕ) (t : ℝ) :
    complexTrace N ((t:ℂ)*I)=
      ((Real.exp (-(t^2)/2)*associatedAtNeg N (-(t^2))/(N:ℝ):ℝ):ℂ) := by
  rw [trace_entire_identity,exactTrace,mul_pow,Complex.I_sq]
  have E : (t:ℂ)^2 * (-1) = ((-(t^2):ℝ):ℂ) := by push_cast;ring
  rw [E,associatedAtNeg]
  push_cast
  rfl
#print axioms trace_entire_identity
#print axioms measured_fourier
end AdS5CFT4.Localization.SphereYMHeat
