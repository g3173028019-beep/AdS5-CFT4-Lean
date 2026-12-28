import AdS5CFT4.Moduli.VectorHiggs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! An independent classical D3/F1 check on the SYM Coulomb branch.

Physical INPUT: the D3 string-frame static metric with parallel factor
H^(-1/2) and transverse factor H^(1/2), the fundamental string tension
1/(2πα′), and the scalar-to-position normalization r_a=2πα′ x_a.
The warp cancellation, length bound, actual straight minimizer, and
agreement with the already-derived field-theory squared masses are
consequences. We do not infer the ten-dimensional background from SYM. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix MeasureTheory Set
open scoped BigOperators Interval

abbrev D3Transverse := EuclideanSpace ℝ (Fin 6)
abbrev D3Parallel := EuclideanSpace ℝ (Fin 3)

def scalarCoordinates (u : RealSix) : D3Transverse := WithLp.toLp 2 u

def stringScale (α : ℝ) : ℝ := 2 * Real.pi * α
def stringTension (α : ℝ) : ℝ := (stringScale α)⁻¹
def branePosition (α : ℝ) (x : RealSix) : D3Transverse := stringScale α • scalarCoordinates x

theorem stringScale_pos {α : ℝ} (hα : 0 < α) : 0 < stringScale α :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) hα

/-- Induced static-gauge Lorentzian worldsheet Gram matrix. u is allowed
a nonzero three-brane-parallel velocity and v a transverse velocity. -/
def inducedWorldsheet (H : ℝ) (u : D3Parallel) (v : D3Transverse) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(Real.sqrt H)⁻¹, 0; 0, (Real.sqrt H)⁻¹*‖u‖^2 + Real.sqrt H * ‖v‖^2]

def stringSpeed (H : ℝ) (u : D3Parallel) (v : D3Transverse) : ℝ :=
  Real.sqrt (-(inducedWorldsheet H u v).det)

theorem induced_negative_det {H : ℝ} (hH : 0 < H) (u : D3Parallel) (v : D3Transverse) :
    -(inducedWorldsheet H u v).det = ‖v‖^2 + H⁻¹ * ‖u‖^2 := by
  have hs := Real.sqrt_pos.mpr hH
  have hsq := Real.sq_sqrt hH.le
  simp only [inducedWorldsheet, Matrix.det_fin_two_of, zero_mul, sub_zero]
  field_simp
  nlinarith [hsq]

theorem transverse_speed {H : ℝ} (hH : 0 < H) (v : D3Transverse) :
    stringSpeed H 0 v = ‖v‖ := by
  simp [stringSpeed,induced_negative_det hH]

theorem stringSpeed_lower {H : ℝ} (hH : 0 < H) (u : D3Parallel) (v : D3Transverse) :
    ‖v‖ ≤ stringSpeed H u v := by
  rw [stringSpeed,induced_negative_det hH]
  have h := Real.sqrt_le_sqrt (show ‖v‖^2 ≤ ‖v‖^2 + H⁻¹*‖u‖^2 by exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hH.le) (sq_nonneg _)))
  simpa using h

/-- Static Nambu–Goto energy per unit worldvolume time, permitting
parallel spatial bending. dr,du are the actual velocities of the embedding
when used in the variational bound below. -/
def f1Energy (α : ℝ) (H : ℝ → ℝ) (du : ℝ → D3Parallel) (dr : ℝ → D3Transverse) : ℝ :=
  stringTension α * ∫ s in (0 : ℝ)..1, stringSpeed (H s) (du s) (dr s)

/-- Calibration by endpoint distance. No assumption that a minimizing
string is radial or that the harmonic factor is constant is made. H may
be undefined/totalized at brane endpoints, since only 0<s<1 is used. -/
theorem f1_distance_bound {α : ℝ} (hα : 0 < α) (H : ℝ → ℝ)
    (du : ℝ → D3Parallel) (r dr : ℝ → D3Transverse)
    (hH : ∀ s ∈ Ioo (0:ℝ) 1, 0 < H s) (hr : ContinuousOn r (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt r (dr s) s)
    (hi : IntervalIntegrable dr volume 0 1)
    (hE : IntervalIntegrable (fun s ↦ stringSpeed (H s) (du s) (dr s)) volume 0 1) :
    stringTension α * ‖r 1 - r 0‖ ≤ f1Energy α H du dr := by
  unfold f1Energy
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (stringScale_pos hα).le)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hr hd hi]
  exact (intervalIntegral.norm_integral_le_integral_norm (f := dr) zero_le_one).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi.norm hE
      fun s hs ↦ stringSpeed_lower (hH s hs) (du s) (dr s))

theorem f1_straight_energy {α : ℝ} (H : ℝ → ℝ) (a b : D3Transverse)
    (hH : ∀ s ∈ Ioo (0:ℝ) 1, 0 < H s) :
    f1Energy α H (fun _ ↦ 0) (fun _ ↦ b-a) = stringTension α * ‖b-a‖ := by
  unfold f1Energy
  congr 1
  calc
    _ = ∫ _ in (0:ℝ)..1, ‖b-a‖ := intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      fun s hs ↦ transverse_speed (hH s hs) (b-a)
    _ = _ := by simp

/-- The integrand used for saturation is the actual derivative of the
straight string embedding; the length bound permits nonstraight competitors. -/
theorem straight_has_velocity (a b : D3Transverse) (s : ℝ) :
    HasDerivAt (AffineMap.lineMap a b) (b-a) s := AffineMap.hasDerivAt_lineMap

theorem scalar_distance_sq {N : ℕ} (x : Positions N) (a b : Fin N) :
    ‖scalarCoordinates (x b) - scalarCoordinates (x a)‖^2 = massSq (displacement x a b) := by
  rw [norm_sub_rev,EuclideanSpace.real_norm_sq_eq]
  rfl

theorem open_string_mass {N : ℕ} {α : ℝ} (hα : 0 < α) (x : Positions N) (a b : Fin N) :
    stringTension α * ‖branePosition α (x b) - branePosition α (x a)‖ =
      Real.sqrt (massSq (displacement x a b)) := by
  rw [← scalar_distance_sq x a b,Real.sqrt_sq (norm_nonneg _)]
  simp only [branePosition,← smul_sub, norm_smul,Real.norm_eq_abs,
    abs_of_pos (stringScale_pos hα),stringTension,← mul_assoc,
    inv_mul_cancel₀ (stringScale_pos hα).ne',one_mul]

/-- Classical dictionary endpoint with its dimensional input exposed.
The RHS is the scalar Hessian/vector kinetic eigenvalue, not an
independently defined mass supplied to force agreement. -/
theorem straight_string_matches_SYM {N : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Positions N) (a b : Fin N) (H : ℝ → ℝ)
    (hH : ∀ s ∈ Ioo (0:ℝ) 1, 0 < H s) :
    (f1Energy α H (fun _ ↦ 0) (fun _ ↦ branePosition α (x b) - branePosition α (x a)))^2 =
      massSq (displacement x a b) := by
  rw [f1_straight_energy H _ _ hH, open_string_mass hα x a b]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (displacement x a b i))

#print axioms f1_distance_bound
#print axioms straight_string_matches_SYM
end AdS5CFT4.Moduli
