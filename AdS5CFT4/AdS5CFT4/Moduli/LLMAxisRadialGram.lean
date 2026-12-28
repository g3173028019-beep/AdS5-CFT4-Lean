import AdS5CFT4.Moduli.LLMBargmannProbeRows
import AdS5CFT4.Moduli.LLMPoissonMass
/-! Exact angular cancellation for arbitrary radial tests in the
original complex Bargmann orbitals, not an iid sampling ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre MeasureTheory Finset Complex
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
open AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments
open scoped ComplexConjugate BigOperators

def radialTest(f:ℝ→ℂ)(z:ℂ):ℂ:=f (‖z‖^2)

theorem true_radial_gram {N:ℕ}(u:Fin N→ℕ)(f:ℝ→ℂ)(a b:Fin N):
 gram u (radialTest f) a b=
  ((Real.pi:ℂ)⁻¹/((u a).factorial:ℂ))*
  ∫z:ℂ,radialTest f z*kernel (u a) (u b) z:=by
 unfold gram pair
 rw [μ,integral_withDensity_eq_integral_smul density_measurable,←integral_const_mul]
 apply integral_congr_ae
 filter_upwards with z
 have E:=density_kernel (u a) (u b) z
 rw [NNReal.smul_def,Complex.real_smul] at E
 rw [NNReal.smul_def,Complex.real_smul]
 calc
  _=radialTest f z*((density z:ℝ):ℂ)*bare (u a) (u b) z/(u a).factorial:=by ring
  _=radialTest f z*(((density z:ℝ):ℂ)*bare (u a) (u b) z)/(u a).factorial:=by ring
  _=_:=by rw [E];ring

theorem radial_gram_offdiag {N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)
 (f:ℝ→ℂ){a b:Fin N}(ab:a≠b):
 gram u (radialTest f) a b=0:=by
 obtain ⟨t,T⟩:=negative_character (hu.ne ab)
 let F:ℂ→ℂ:=fun z=>radialTest f z*kernel (u a) (u b) z
 have E: (∫z:ℂ,F (rotation t z))=∫z:ℂ,F z:=
   (rotation t).measurePreserving.integral_comp (rotation t).toHomeomorph.measurableEmbedding F
 have J(z:ℂ):F (rotation t z)= -F z:=by
  unfold F radialTest
  rw [(rotation t).norm_map,rotation_kernel,T]
  ring
 simp_rw [J,integral_neg] at E
 have Z:(∫z:ℂ,F z)=0:=by linear_combination -E/2
 rw [true_radial_gram]
 change ((Real.pi:ℂ)⁻¹/((u a).factorial:ℂ))*(∫z:ℂ,F z)=0
 rw [Z,mul_zero]

#print axioms true_radial_gram
#print axioms radial_gram_offdiag
end AdS5CFT4.Moduli.LLM.Probe
