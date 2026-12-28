import AdS5CFT4.SUSY.CompactPositiveMomentDetermination
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
/-! Compact positive L¹ density determination, with actual measured
moments. Weighted finite measures and their Radon-Nikodym uniqueness
bind the abstract characteristic-function result back to densities. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Set Filter MeasureTheory
open scoped Topology Classical ENNReal

def momentDensity(μ:Measure ℝ)(f:ℝ→ℝ):Measure ℝ:=μ.withDensity (fun x=>ENNReal.ofReal (f x))

lemma actual_momentDensity_finite{μ:Measure ℝ}{f:ℝ→ℝ}(I:Integrable f μ)(P:∀ᵐ x ∂μ,0≤f x):
    IsFiniteMeasure (momentDensity μ f):=by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_ofReal P).mp I.2).ne

lemma actual_momentDensity_support{μ:Measure ℝ}{f:ℝ→ℝ}(S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1):
    ∀ᵐ x ∂momentDensity μ f,x∈Icc (0:ℝ) 1:=
  (withDensity_absolutelyContinuous μ _).ae_le S

lemma actual_momentDensity_read{μ:Measure ℝ}{f:ℝ→ℝ}(M:AEMeasurable f μ)(P:∀ᵐ x ∂μ,0≤f x)(n:ℕ):
    (∫x,x^n ∂momentDensity μ f)=∫x,f x*x^n ∂μ:=by
  unfold momentDensity
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f:=fun x=>ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp_aemeasurable M)
    (.of_forall fun x=>ENNReal.ofReal_lt_top) (fun x:ℝ=>x^n)]
  apply integral_congr_ae
  filter_upwards [P] with x hp
  rw [ENNReal.toReal_ofReal hp,smul_eq_mul]

theorem actual_compact_density_determined(μ:Measure ℝ)[SigmaFinite μ](S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1)
    (f g:ℝ→ℝ)(I:Integrable f μ)(J:Integrable g μ)
    (P:∀ᵐ x ∂μ,0≤f x)(Q:∀ᵐ x ∂μ,0≤g x)
    (H:∀n:ℕ,(∫x,f x*x^n ∂μ)=(∫x,g x*x^n ∂μ)):f=ᵐ[μ]g:=by
  letI:=actual_momentDensity_finite I P
  letI:=actual_momentDensity_finite J Q
  have E:momentDensity μ f=momentDensity μ g:=by
    apply actual_compact_measure_determined _ _ (actual_momentDensity_support S) (actual_momentDensity_support S)
    intro n
    rw [actual_momentDensity_read I.aemeasurable P n,actual_momentDensity_read J.aemeasurable Q n,H]
  have F: (fun x=>ENNReal.ofReal (f x))=ᵐ[μ](fun x=>ENNReal.ofReal (g x)):=
    (withDensity_eq_iff_of_sigmaFinite (ENNReal.measurable_ofReal.comp_aemeasurable I.aemeasurable)
      (ENNReal.measurable_ofReal.comp_aemeasurable J.aemeasurable)).mp E
  filter_upwards [P,Q,F] with x hp hq h
  exact ENNReal.ofReal_eq_ofReal_iff hp hq |>.mp h

#print axioms actual_compact_density_determined
end AdS5CFT4.SUSY.CollinearCauchy
