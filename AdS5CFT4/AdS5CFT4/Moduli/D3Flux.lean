import AdS5CFT4.Moduli.D3Harmonic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Flux normalization of the single D3 throat. Use the physical RR
normalization F₅,mag = −(*₆ dH)/g_s, hence ∫F₅/(2πα′^(1/2))⁴ counts D3
branes. The flux quantum and the D3 five-form ansatz are inputs; the
sphere area, normal derivative, radius independence and coefficient of
the 1/r⁴ harmonic function are derived. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix MeasureTheory Metric Set
open scoped BigOperators Matrix

abbrev FiveSphere := Metric.sphere (0 : D3Transverse) 1
def sphereMeasure : Measure FiveSphere := (volume : Measure D3Transverse).toSphere

/-- Actual angular area of S⁵ with radius one, from the six-dimensional
Euclidean volume and angular disintegration (not a convention for flux). -/
theorem fiveSphere_area : sphereMeasure.real univ = Real.pi^3 := by
  rw [sphereMeasure,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ D3Transverse = 2*3 by simp) _ _]
  norm_num [D3Transverse, Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^3 / 6)]
  <;> ring

theorem sq_scaled_sphere {r : ℝ} (hr : 0 < r) (ω : FiveSphere) :
    transverseSq (r • (ω : D3Transverse)) = r^2 := by
  rw [transverseSq_norm,norm_smul,norm_eq_of_mem_sphere ω, Real.norm_eq_abs,abs_of_pos hr,mul_one]

theorem dot_scaled_sphere (r : ℝ) (ω : FiveSphere) :
    transverseDot (r • (ω : D3Transverse)) (ω : D3Transverse) = r := by
  have s : transverseSq (ω : D3Transverse) = 1 := by
    rw [transverseSq_norm,norm_eq_of_mem_sphere ω,one_pow]
  calc
    _ = r * transverseSq (ω : D3Transverse) := by
      unfold transverseDot transverseSq
      simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = r := by rw [s,mul_one]

theorem normal_derivative_sphere (h C : ℝ) {r : ℝ} (hr : 0 < r) (ω : FiveSphere) :
    deriv (fun s : ℝ ↦ radialH h C (r • (ω : D3Transverse) + s • (ω : D3Transverse))) 0 =
      -4*C/r^5 := by
  have hu : r • (ω:D3Transverse) ≠ 0 := by
    apply smul_ne_zero hr.ne'
    have hnorm := norm_eq_of_mem_sphere ω
    intro e
    simp [e] at hnorm
  rw [(radialH_directional h C hu (ω:D3Transverse)).deriv, dot_scaled_sphere,
    sq_scaled_sphere hr, ← pow_mul]
  field_simp

/-- The usual r⁵ Jacobian in the flux integral follows from the
five-dimensional tangential Gram determinant on the actual Euclidean
sphere. Any orthonormal angular frame gives the same dilation. -/
def tangentGram (E : Fin 5 → D3Transverse) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ transverseDot (E i) (E j)

theorem area_sphere_dilation (E : Fin 5 → D3Transverse) (ortho : tangentGram E = 1)
    {r : ℝ} (hr : 0 < r) :
    Real.sqrt (tangentGram (fun i ↦ r • E i)).det = r^5 := by
  have sc : tangentGram (fun i ↦ r • E i) = (r^2) • tangentGram E := by
    ext i j
    change ∑ k, ((r • E i) k) * ((r • E j) k) = r^2 * ∑ k, E i k * E j k
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [sc,ortho,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
  rw [show (r^2)^5 = (r^5)^2 by ring,Real.sqrt_sq (by positivity)]

/-- Outward magnetic RR five-form flux, pulled back on the sphere via
its actual radial derivative and the Euclidean angular area measure. -/
def magneticFiveFlux (gs h C r : ℝ) : ℝ :=
  ∫ ω : FiveSphere, (-r^5/gs) *
    deriv (fun s : ℝ ↦ radialH h C (r • (ω:D3Transverse) + s • (ω:D3Transverse))) 0
      ∂sphereMeasure

theorem integrated_five_flux (gs h C : ℝ) {r : ℝ} (hr : 0 < r) :
    magneticFiveFlux gs h C r = (4*Real.pi^3/gs)*C := by
  unfold magneticFiveFlux
  simp only [normal_derivative_sphere h C hr,integral_const,smul_eq_mul,fiveSphere_area]
  by_cases hg : gs = 0
  · simp [hg]
  · field_simp

/-- With the *separate* IIB charge quantization input, the coefficient
of the harmonic Green function is fixed, not inserted into H by hand.
Equivalently one may rescale F₅ by g_s provided one also rescales the
flux quantum by g_s. -/
theorem quantized_flux_iff_charge {gs α r : ℝ} (hg : 0 < gs) (hr : 0 < r) (h C : ℝ) (N : ℕ) :
    magneticFiveFlux gs h C r = (2*Real.pi)^4*α^2*N ↔ C = 4*Real.pi*gs*N*α^2 := by
  rw [integrated_five_flux gs h C hr]
  have hp : (2*Real.pi)^4 * α^2 * N = (4*Real.pi^3/gs)*(4*Real.pi*gs*N*α^2) := by
    field_simp
    ring
  rw [hp,mul_right_inj' (by positivity : 4*Real.pi^3/gs ≠ 0)]

#print axioms fiveSphere_area
#print axioms integrated_five_flux
#print axioms quantized_flux_iff_charge
end AdS5CFT4.Moduli
