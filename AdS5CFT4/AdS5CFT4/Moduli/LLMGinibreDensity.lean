import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Gamma

/-! The full N²-entry Gaussian in row/column coordinates is genuinely
an isotropic density, not a Vandermonde eigenvalue ansatz. Preparation
for a QR computation of the determinant-power two-point coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ density density_coe density_measurable)
open AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments (radial radial_integrable)
open Real MeasureTheory Set Finset
open scoped Topology ENNReal NNReal BigOperators
def joint {ι:Type*}[Fintype ι](x:ι→ℂ):ℝ≥0:=∏i,density (x i)
theorem one_integrable:Integrable (fun z:ℂ↦(density z:ℝ)):=by
  simp_rw [density_coe];apply Integrable.const_mul
  have h:=radial_integrable 0;unfold radial at h;simpa using h

theorem joint_density(ι:Type*)[Fintype ι]:
    ensemble ι = (volume:Measure (ι→ℂ)).withDensity (fun x↦(joint x:ℝ≥0∞)):=by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  have h(i:ι):Integrable (fun z:ℂ↦(density z:ℝ)) (volume.restrict (s i)):=one_integrable.integrableOn
  have p:Integrable (fun x:ι→ℂ↦(joint x:ℝ)) (Measure.pi fun i↦volume.restrict (s i)):=by
    simpa [joint] using Integrable.fintype_prod (f:=fun (_:ι) z↦(density z:ℝ)) h
  rw [lintegral_coe_eq_integral _ p]
  simp_rw [joint,NNReal.coe_prod]
  rw [integral_fintype_prod_eq_prod (μ:=fun i:ι↦volume.restrict (s i)) (fun (_:ι) z↦(density z:ℝ))]
  have each(i:ι): μ (s i)=ENNReal.ofReal (∫z in s i,(density z:ℝ)):=by
    rw [μ,withDensity_apply _ (hs i),lintegral_coe_eq_integral _ (h i)]
  simp_rw [each]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _↦integral_nonneg (fun _↦NNReal.coe_nonneg _))
theorem radial_joint {ι:Type*}[Fintype ι](x:ι→ℂ):
    (joint x:ℝ)=π⁻¹^(Fintype.card ι)*exp (-∑i,‖x i‖^2):=by
  simp [joint,density_coe,Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]

/-- Each independent matrix column really carries the same ensemble.
The uncurry map is checked on all measurable rectangles, not assumed
to preserve arbitrary correlated entries. -/
theorem flat_entries (ι κ:Type*)[Fintype ι][Fintype κ]:
    MeasurePreserving (fun A:ι→κ→ℂ↦Function.uncurry A)
      (Measure.pi fun _:ι↦ensemble κ) (ensemble (ι×κ)):=by
  classical
  have meas:Measurable (fun A:ι→κ→ℂ↦Function.uncurry A):=by
    apply measurable_pi_lambda;intro ij;exact (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  refine ⟨meas,?_⟩
  unfold ensemble
  symm;apply Measure.pi_eq
  intro s hs;rw [Measure.map_apply meas (MeasurableSet.univ_pi hs)]
  have h:(fun A:ι→κ→ℂ↦Function.uncurry A) ⁻¹' (univ.pi s)=
      univ.pi (fun i:ι↦univ.pi (fun j:κ↦s (i,j))):=by ext A;simp [Set.mem_univ_pi,Prod.forall]
  rw [h,Measure.pi_pi,Fintype.prod_prod_type]
  apply prod_congr rfl;intro i _;rw [Measure.pi_pi]
#print axioms joint_density
#print axioms flat_entries
end AdS5CFT4.Moduli.LLM.Ginibre
