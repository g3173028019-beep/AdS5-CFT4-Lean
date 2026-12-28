import AdS5CFT4.Moduli.D3Throat

/-! S⁵ singlet Einstein–Hilbert coefficient. The unwarped product has a
five-dimensional external metric of either signature; only the coefficient
of its *external* scalar curvature is at issue. Internal curvature and RR
terms contribute potentials, not this kinetic coefficient. No assumptions
on the boundary Weyl anomaly are made in this module. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix MeasureTheory Set
open scoped BigOperators

abbrev Metric5 := Matrix (Fin 5) (Fin 5) ℝ

/-- The external density is left arbitrary. In any orthonormal angular
frame the metric on the sphere tangent space is L²I; the full block
determinant gives L⁵, including when the external determinant is negative. -/
theorem product_volume_density (g : Metric5) {L : ℝ} (hL : 0 < L) :
    Real.sqrt |(Matrix.fromBlocks g (0:Metric5) 0 ((L^2) • (1:Metric5))).det| =
      L^5 * Real.sqrt |g.det| := by
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (L^2)^5),
    Real.sqrt_mul (abs_nonneg _),show (L^2)^5 = (L^5)^2 by ring,
    Real.sqrt_sq (by positivity),mul_comm]

/-- The coefficient multiplying √|g₅|R₅ after integrating the angular
zero mode. No normalized probability measure is substituted for the
geometric angular measure. -/
def reducedEH (L G10 R : ℝ) : ℝ :=
  ∫ _ : FiveSphere, L^5*R/(16*Real.pi*G10) ∂sphereMeasure

theorem reducedEH_density (L G10 R : ℝ) :
    reducedEH L G10 R = (Real.pi^3 * L^5) * R/(16*Real.pi*G10) := by
  simp [reducedEH,fiveSphere_area,smul_eq_mul]
  ring

/-- Matching arbitrary external curvature densities, instead of defining
G₅ by the desired formula, characterizes the reduced Newton constant. -/
def EHZeroModeMatches (L G10 G5 : ℝ) : Prop := ∀ R : ℝ, reducedEH L G10 R = R/(16*Real.pi*G5)

theorem EHZeroMode_iff_newton {L G10 G5 : ℝ} (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) :
    EHZeroModeMatches L G10 G5 ↔ G5 = G10/(Real.pi^3*L^5) := by
  constructor
  · intro h
    have h1 := h 1
    rw [reducedEH_density] at h1
    apply (eq_div_iff (by positivity)).mpr
    field_simp at h1
    linear_combination h1
  · rintro rfl R
    rw [reducedEH_density]
    field_simp
    <;> ring

/-- The five-dimensional normalization with no input from FG holographic
renormalization: measured S⁵ volume, D3 charge quantization, and physical
IIB normalization 16πG₁₀=(2π)⁷g_s²α′⁴ suffice. -/
theorem D3_five_newton_factor {gs α L G10 G5 r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5) :
    Real.pi * L^3 / (8*G5) = (N:ℝ)^2/4 := by
  have rad := (quantized_flux_iff_charge hg hr 1 (L^4) N).mp quantized
  rw [(EHZeroMode_iff_newton hL h10 h5).mp reduced]
  have h10' : G10 = 8 * Real.pi^6*gs^2*α^4 := by
    apply (mul_left_cancel₀ (show (16:ℝ)*Real.pi ≠ 0 by positivity))
    linear_combination iib
  rw [h10']
  field_simp
  linear_combination 4 * ((L^4) + 4*Real.pi*gs*N*α^2) * rad

#print axioms product_volume_density
#print axioms EHZeroMode_iff_newton
#print axioms D3_five_newton_factor
end AdS5CFT4.Moduli
