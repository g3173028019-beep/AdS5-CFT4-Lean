import AdS5CFT4.Localization.D5GeneralWorldsheet
import AdS5CFT4.Localization.WavyBridge
import AdS5CFT4.Localization.CanonicalD5MeasuredResponse
/-! # D5 antisymmetric defect displacement at fixed charge and latitude
The arbitrary induced two-metric DBI and its true electric Routhian
are established in D5GeneralWorldsheet. Under the standard Wick
rotation of the fixed-charge action, the effective Euclidean
Nambu–Goto coefficient is the actual wrapped scale times sin³θ.
This same physical coefficient multiplies the previously derived
nonconstant transverse line area variation and its Abel Fourier
inverse. Flux quantization fixes the absolute normalization.
Only the frozen-latitude external displacement sector is included;
coupled worldvolume fluctuations and string loop corrections are
not inferred.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.D5WavyResponse
open D5Flux WavyLine
def effective(L gs α θ:ℝ):ℝ:=scale L gs α*(sin θ)^3
theorem effective_exact {L gs α r θ:ℝ}(L0:0<L)(G:0<gs)(A0:0<α)(R0:0<r)
    (N:ℕ)(flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    effective L gs α θ=(N:ℝ)*(L^2/α)*(sin θ)^3/(3*π^2):=by
  rw [effective,(quantized_scale L0 G A0 R0 N flux).1]
  ring
theorem d5_symbol {k:ℝ}(K:k≠0)(L gs α θ:ℝ):
    (∀ {ε:ℝ},0<ε→Tendsto (fun a:ℝ ↦-(effective L gs α θ)*(2*renormalizedShift a (abs k) ε/a^2))
      (𝓝[≠] (0:ℝ)) (𝓝 (effective L gs α θ*(abs k)^3/(1+(abs k)*ε)))) ∧
    Tendsto (fun ε:ℝ ↦effective L gs α θ*(abs k)^3/(1+(abs k)*ε))
      (𝓝[>] (0:ℝ)) (𝓝 (effective L gs α θ*(abs k)^3)):=symbol_log_weight K _
theorem separated {L gs α r θ lam s:ℝ}(L0:0<L)(G:0<gs)(A0:0<α)(R0:0<r)(S:s≠0)
    (N:ℕ)(flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (dictionary:L^2/α=√lam):
    Tendsto (fun η ↦effective L gs α θ*abelKernel η s) (𝓝[>] (0:ℝ))
      (𝓝 (2*(N:ℝ)*√lam*(sin θ)^3/(π^3*s^4))):=by
  have H:=(separated_kernel S).const_mul (effective L gs α θ)
  convert H using 1
  rw [effective_exact L0 G A0 R0 N flux,dictionary]
  field_simp [pi_ne_zero,S] <;>ring
def bulkB(N:ℕ)(lam θ:ℝ):ℝ:=(N:ℝ)*√lam*(sin θ)^3/(6*π^3)
theorem ward_ratio {N:ℕ}(N0:0<N){lam:ℝ}(L0:0<lam)(θ:ℝ):
    bulkB N lam θ/((N:ℝ)*√lam)=(sin θ)^3/(6*π^3) ∧
    (12:ℝ)*bulkB N lam θ=2*(N:ℝ)*√lam*(sin θ)^3/π^3:=by
  unfold bulkB
  constructor
  · field_simp [pi_ne_zero,show (N:ℝ)≠0 by positivity,(sqrt_pos.2 L0).ne']
  · field_simp [pi_ne_zero] <;>ring
-- The actual previously verified fixed-filling/strong value limits are kept
-- explicit to avoid restoring the unrelated historical planar closure.
theorem ordered_dictionary(θ:ℝ)(k:ℕ→ℕ)(K:∀N,k N≤N)(F:ℝ→ℝ)
    (fixed:∀b:ℝ,0<b→Tendsto (fun N ↦CanonicalD5Response.sourceRate N (k N) b/b) atTop (𝓝 (F b)))
    (strong:Tendsto F atTop (𝓝 (2/(3*π)*(sin θ)^3))){ε:ℝ}(E:0<ε):
    ∀ᶠb:ℝ in atTop,∀ᶠN:ℕ in atTop,
      |CanonicalD5MeasuredResponse.response (CanonicalD5MeasuredResponse.loopSU N (k N)) (b^2)/((N:ℝ)*b)-
        (sin θ)^3/(6*π^3)|<ε:=by
  have Q:2/(3*π)*(sin θ)^3/(4*π^2)=(sin θ)^3/(6*π^3):=by field_simp [pi_ne_zero] <;>ring
  simpa only [Q] using CanonicalD5MeasuredResponse.physical_ordered k K F _ fixed strong E
#print axioms effective_exact
#print axioms d5_symbol
#print axioms separated
#print axioms ward_ratio
#print axioms ordered_dictionary
end AdS5CFT4.Localization.D5WavyResponse
