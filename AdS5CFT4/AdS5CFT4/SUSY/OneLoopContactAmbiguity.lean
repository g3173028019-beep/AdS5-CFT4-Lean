import AdS5CFT4.SUSY.LightconeStringContacts
import AdS5CFT4.SUSY.OneLoopClosedDiscontinuity

/-! # Local counterterms do not change the first quantum double-log coefficient
The result uses the *full position inverse Mellin integral* of any finite
sum of contact polynomials on the physical Mellin plane. No unregulated
infinite one-loop exchange amplitude or dispersive subtraction is assumed. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open Lightcone StrongIntegrated Schwinger Hahn

def doubleScale (U:ℝ):ℂ:=(U:ℂ)^2*(log U:ℂ)^2

theorem local_invisible {M:Amp}{s:List Term}
    (eq:∀p q:ℂ,M p q (2-p-q)=basisSum s p q (2-p-q)) {V:ℝ}(v:0<V):
    Tendsto (fun U↦invM M U V/doubleScale U) (𝓝[>] 0) (𝓝 0):=by
  have R:Tendsto (fun U:ℝ↦(log U)⁻¹) (𝓝[>] 0) (𝓝 0):=
    tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have C:Tendsto (fun U:ℝ↦(log U:ℂ)⁻¹) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp R
  have T:=(shell_match eq v).mul C
  rw [mul_zero] at T;apply T.congr'
  filter_upwards with U
  simp only [normalized,doubleScale,div_eq_mul_inv,mul_inv_rev,inv_pow];ring

/-- The observable coefficient, not the actual ambiguous amplitude, is unique.
The input may be any normalization or any separately regulated exchange sum
whose leading double logarithm exists. -/
theorem ambiguous_correlator {F:ℝ→ℂ}{M:Amp}{s:List Term}{V:ℝ}(v:0<V)
    (eq:∀p q:ℂ,M p q (2-p-q)=basisSum s p q (2-p-q))
    {K:ℂ}(h:Tendsto (fun U↦F U/doubleScale U) (𝓝[>] 0) (𝓝 K)):
    Tendsto (fun U↦(F U+invM M U V)/doubleScale U) (𝓝[>] 0) (𝓝 K):=by
  simpa only [add_div,add_zero] using h.add (local_invisible eq v)

#print axioms local_invisible
#print axioms ambiguous_correlator
end AdS5CFT4.SUSY.OneLoopLC
