import Mathlib.Analysis.Complex.CauchyIntegral
/-! Actual circular resolvent integrals for an isolated finite-Hermitian
spectral cluster. The contour must avoid every energy. Both same-energy
directions of the double resolvent vanish, including coincident eigenvalues. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Complex Set Metric MeasureTheory

def normalizer : ℂ := (2 * Real.pi * I)⁻¹

def indicator (c w : ℂ) (r : ℝ) : ℂ := by
  classical
  exact if w ∈ ball c r then 1 else 0

lemma normalizer_mul : normalizer * (2 * Real.pi * I) = 1 := by
  unfold normalizer
  exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)

lemma pole_free (c w z : ℂ) (r : ℝ) (hw : w ∉ sphere c r) (hz : z ∈ sphere c r) :
    z-w ≠ 0 := sub_ne_zero.mpr fun e => hw (e ▸ hz)

lemma simple_integrable (c w : ℂ) (r : ℝ) (hw : w ∉ sphere c |r|) :
    CircleIntegrable (fun z => (z-w)⁻¹) c r := by
  apply ContinuousOn.circleIntegrable'
  exact (continuousOn_id.sub continuousOn_const).inv₀
    (fun z hz => pole_free c w z |r| hw hz)

theorem literal_simple (c w : ℂ) (r : ℝ) (hr : 0 < r) (hw : w ∉ sphere c r) :
    normalizer * (∮ z in C(c,r), (z-w)⁻¹) = indicator c w r := by
  unfold indicator
  split_ifs with H
  · rw [circleIntegral.integral_sub_inv_of_mem_ball H, normalizer_mul]
  · have hn : r < dist w c := by
      have A := not_lt.mp (show ¬ dist w c < r from H)
      have B : dist w c ≠ r := hw
      exact lt_of_le_of_ne A (Ne.symm B)
    have W : ∀ z ∈ closedBall c r, z-w ≠ 0 := by
      intro z hz E
      have zh : z=w := sub_eq_zero.mp E
      subst z
      exact (not_le.mpr hn) hz
    have G : (∮ z in C(c,r), (z-w)⁻¹)=0 := by
      apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le (s:=∅) countable_empty
      · exact (continuousOn_id.sub continuousOn_const).inv₀ W
      · intro z hz
        exact (differentiableAt_id.sub_const w).inv (W z (ball_subset_closedBall hz.1))
    rw [G,mul_zero]

theorem literal_double_same (c w : ℂ) (r : ℝ) :
    (∮ z in C(c,r), (z-w)⁻¹*(z-w)⁻¹)=0 := by
  convert circleIntegral.integral_sub_zpow_of_ne (n:=(-2:ℤ)) (by decide) c w r using 2
  simp [zpow_neg, pow_two]

theorem literal_double_distinct(c x y:ℂ)(r:ℝ)(hr:0<r)
    (hx:x∉sphere c r)(hy:y∉sphere c r)(D:x≠y):
    normalizer*(∮z in C(c,r),(z-x)⁻¹*(z-y)⁻¹)=
      (indicator c x r-indicator c y r)/(x-y):=by
  have E:(∮z in C(c,r),(z-x)⁻¹*(z-y)⁻¹)=
      (x-y)⁻¹*(∮z in C(c,r),(z-x)⁻¹-(z-y)⁻¹):=by
    rw [←circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr hr.le
    intro z hz
    dsimp
    have X:=pole_free c x z r hx hz
    have Y:=pole_free c y z r hy hz
    field_simp
    ring
  rw [E,circleIntegral.integral_sub,
    ←literal_simple c x r hr hx,←literal_simple c y r hr hy]
  · ring
  · exact simple_integrable c x r (by simpa [abs_of_pos hr] using hx)
  · exact simple_integrable c y r (by simpa [abs_of_pos hr] using hy)

#print axioms literal_simple
#print axioms literal_double_same
#print axioms literal_double_distinct
end AdS5CFT4.SUSY.Riesz
