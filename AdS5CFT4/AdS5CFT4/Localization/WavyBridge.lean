import AdS5CFT4.Localization.WavyVariation
import AdS5CFT4.Localization.DefectKernel

/-! # Circle/line bridge: independently normalized classical displacement response
The string-to-gauge inputs are named physically: NG tension T=ℓ²/(2πα′),
ℓ²/α′=√λ and the 4d defect Ward identity C_D=12 B. We show the
actual line log-weight Hessian has symbol T|k|³, with inverse transform
6T/(π s⁴) at separated points. Independently the localized circle response
has the same leading coefficient after multiplying by 12. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WavyLine

def tension (ell alphaSq : ℝ) := ell^2/(2*π*alphaSq)

theorem symbol_log_weight {k : ℝ} (hk : k≠0) (T : ℝ) :
    (∀ {ε : ℝ}, 0<ε → Tendsto
      (fun a : ℝ ↦ -T*(2*renormalizedShift a (abs k) ε/a^2)) (𝓝[≠] (0:ℝ))
      (𝓝 (T*(abs k)^3/(1+(abs k)*ε)))) ∧
    Tendsto (fun ε : ℝ ↦ T*(abs k)^3/(1+(abs k)*ε)) (𝓝[>] (0:ℝ)) (𝓝 (T*(abs k)^3)) := by
  constructor
  · intro ε he
    convert ((wavy_symbol hk).1 he).const_mul (-T) using 2 <;> ring
  · convert (wavy_symbol hk).2.const_mul (-T) using 2
    all_goals ring

/-- Separated-point classical five-dimensional string result, including its real normalization. -/
theorem position_response {s lam ell alphaSq : ℝ} (hs : s≠0)
    (dictionary : ell^2/alphaSq=√lam) :
    Tendsto (fun η : ℝ ↦ tension ell alphaSq*abelKernel η s) (𝓝[>] (0:ℝ))
      (𝓝 (3*√lam/(π^2*s^4))) := by
  have H := (separated_kernel hs).const_mul (tension ell alphaSq)
  convert H using 2
  rw [←dictionary]; unfold tension;ring

/-- The first difference from classical gravity is *derived on the gauge side*
after taking planar rank. No quantum-string determinant is inferred. -/
theorem displacement_classical_gap :
    Tendsto (fun lam : ℝ ↦ 12*circleResponse (fun l ↦ besselRatio (l/4)) lam-3*√lam/π^2)
        atTop (𝓝 (-9/(2*π^2))) := by
  have H := planar_response_strong.const_mul 12
  have h : (12:ℝ)*(-3/(8*π^2)) = -9/(2*π^2) := by ring
  rw [h] at H
  exact H.congr (fun lam ↦ by ring)

/-- One endpoint: true finite-cutoff Hessians, classical response at separated
points, and asymptotic of independently computed planar CFT quantity. -/
theorem wavy_displacement_bridge {k s : ℝ} (hk : k≠0) (hs : s≠0) :
    (∀ (ell alphaSq : ℝ), ∀ {ε : ℝ}, 0<ε → Tendsto
      (fun a : ℝ ↦ -(tension ell alphaSq)*(2*renormalizedShift a (abs k) ε/a^2))
        (𝓝[≠] (0:ℝ)) (𝓝 (tension ell alphaSq*(abs k)^3/(1+(abs k)*ε)))) ∧
    (∀ (lam ell alphaSq : ℝ), ell^2/alphaSq=√lam →
      Tendsto (fun η : ℝ ↦ tension ell alphaSq*abelKernel η s) (𝓝[>] (0:ℝ))
        (𝓝 (3*√lam/(π^2*s^4)))) ∧
    Tendsto (fun lam : ℝ ↦ 12*circleResponse (fun l ↦ besselRatio (l/4)) lam-3*√lam/π^2)
      atTop (𝓝 (-9/(2*π^2))) :=
  ⟨fun _ _ _ he ↦ (symbol_log_weight hk _).1 he,
   fun _ _ _ hd ↦ position_response hs hd,displacement_classical_gap⟩

#print axioms wavy_displacement_bridge
end AdS5CFT4.Localization.WavyLine
