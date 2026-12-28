import AdS5CFT4.Localization.WavyLine

/-! # Cutoff on-shell second variation and its finite part
The quadratic form is obtained as an actual symmetric second variation of
the full induced area, with dominated convergence on the infinite radial
interval. The proper length counterterm is varied at the same UV cutoff. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WavyLine
open WilsonDisk

/-- Cancellation-free continuous extension of twice the area increment over a². -/
def quotient (a p q : ℝ) : ℝ :=
  2*(p+q+a^2*p*q)/(sqrt ((1+a^2*p)*(1+a^2*q))+1)

theorem exact_quotient (a : ℝ) {p q : ℝ} (hp : 0≤p) (hq : 0≤q) :
    2*(sqrt ((1+a^2*p)*(1+a^2*q))-1) = a^2*quotient a p q := by
  unfold quotient
  have h := sq_sqrt (show 0≤(1+a^2*p)*(1+a^2*q) by positivity)
  field_simp [show 0<sqrt ((1+a^2*p)*(1+a^2*q))+1 by positivity]
  nlinarith only [h]

theorem quotient_bound (a : ℝ) {p q : ℝ} (hp : 0≤p) (hq : 0≤q) :
    0≤quotient a p q ∧ quotient a p q ≤ p+q := by
  constructor
  · unfold quotient; positivity
  · by_cases ha : a=0
    · simp [ha,quotient];linarith
    have H := exact_quotient a hp hq
    have h : sqrt ((1+a^2*p)*(1+a^2*q)) ≤ 1+a^2*(p+q)/2 := by
      rw [sqrt_le_left (by positivity)]
      nlinarith only [sq_nonneg (a^2*(p-q))]
    apply (le_of_mul_le_mul_left (a := a^2) _ (sq_pos_of_ne_zero ha))
    rw [←H]; linarith

theorem quotient_zero (p q : ℝ) : quotient 0 p q=p+q := by simp [quotient];ring

def secondDensity (a k ε z : ℝ) :=
  quotient a ((k*radial k ε z)^2) ((radialD k ε z)^2)/z^2

/-- Full nonlinear area difference from the unperturbed straight string.
The displayed density equals the true five-coordinate Gram, see induced_area. -/
def areaShift (a k ε : ℝ) :=
  ∫ z in Ioi ε, density a k z (radial k ε z) (radialD k ε z) -
                  density 0 k z (radial k ε z) (radialD k ε z)

theorem exact_area_shift (a k ε : ℝ) : 2*areaShift a k ε =
    a^2*(∫ z in Ioi ε, secondDensity a k ε z) := by
  simp only [areaShift,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  unfold density secondDensity
  simp only [zero_pow (by decide : 2≠0),zero_mul, add_zero,mul_one,Real.sqrt_one]
  rw [←sub_div,mul_div_assoc',exact_quotient _ (sq_nonneg _) (sq_nonneg _)]
  ring

theorem secondDensity_integral {k ε : ℝ} (hk : 0<k) (he : 0<ε) :
    Tendsto (fun a : ℝ ↦ ∫ z in Ioi ε, secondDensity a k ε z) (𝓝 0)
      (𝓝 (k^2/(ε*(1+k*ε)))) := by
  have en := energy_integral hk he
  rw [←en.2]
  apply tendsto_integral_filter_of_dominated_convergence (energy k ε)
  · apply Filter.Eventually.of_forall; intro a
    apply Measurable.aestronglyMeasurable
    unfold secondDensity quotient radial radialD base; fun_prop
  · apply Filter.Eventually.of_forall
    intro a
    apply Filter.Eventually.of_forall
    intro z
    have h := quotient_bound a (sq_nonneg (k*radial k ε z)) (sq_nonneg (radialD k ε z))
    unfold secondDensity energy
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (sq_nonneg z))]
    exact div_le_div_of_nonneg_right h.2 (sq_nonneg z)
  · exact en.1
  · apply Filter.Eventually.of_forall
    intro z
    have hc : ContinuousAt (fun a : ℝ ↦ quotient a ((k*radial k ε z)^2) ((radialD k ε z)^2)/z^2) 0 := by
      unfold quotient
      fun_prop (disch := positivity)
    simpa only [secondDensity,quotient_zero,energy] using hc.tendsto

/-- The proper rim length per unit line parameter, computed from the *same*
induced metric, not a guessed counterterm for the Jacobi solution. -/
def rimShift (a k ε : ℝ) := (sqrt (1+a^2*k^2)-1)/ε

theorem rim_from_metric {ε k : ℝ} (he : 0<ε) (hk : 0≤k) (a s : ℝ) :
    sqrt (metric (point a k s ε (radial k ε ε)) (ts a k s (radial k ε ε)) (ts a k s (radial k ε ε))) -
      1/ε = rimShift a k ε := by
  rw [(induced_metric _ _ _ _ _ 0).1,normalized_boundary hk he.le, mul_one,
    sqrt_div (by positivity), sqrt_sq he.le,←sub_div,rimShift]

def renormalizedShift (a k ε : ℝ) := areaShift a k ε-rimShift a k ε

theorem second_variation_at_cutoff {k ε : ℝ} (hk : 0<k) (he : 0<ε) :
    Tendsto (fun a : ℝ ↦ 2*renormalizedShift a k ε/a^2) (𝓝[≠] (0:ℝ))
      (𝓝 (-k^3/(1+k*ε))) := by
  have B : ContinuousAt (fun a : ℝ ↦ quotient a (k^2) 0/ε) 0 := by
    unfold quotient;fun_prop (disch := positivity)
  have hb := (secondDensity_integral hk he).sub B.tendsto
  have hc : k^2/(ε*(1+k*ε)) - quotient 0 (k^2) 0/ε = -k^3/(1+k*ε) := by
    rw [quotient_zero,add_zero];field_simp [he.ne',(show (1+k*ε)≠0 by positivity)];ring
  rw [hc] at hb
  apply (hb.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a≠0 := ha
  have hb := exact_quotient a (sq_nonneg k) (le_refl (0:ℝ))
  simp only [mul_zero,add_zero,mul_one] at hb
  change _ = 2*(areaShift a k ε-(sqrt (1+a^2*k^2)-1)/ε)/a^2
  field_simp [ha',he.ne']
  linear_combination (norm:=ring_nf) -ε*(exact_area_shift a k ε)+hb

/-- Order of limits: first the geometric second variation at fixed nonzero
cutoff, then removal of that cutoff. Negative area gives positive log W.
Real momentum κ uses k=(abs κ); no analyticity in κ at cubic order is postulated. -/
theorem wavy_symbol {κ : ℝ} (hn : κ≠0) :
    (∀ {ε : ℝ}, 0<ε → Tendsto
      (fun a : ℝ ↦ 2*renormalizedShift a (abs κ) ε/a^2) (𝓝[≠] (0:ℝ))
        (𝓝 (-(abs κ)^3/(1+(abs κ)*ε)))) ∧
    Tendsto (fun ε : ℝ ↦ -(abs κ)^3/(1+(abs κ)*ε)) (𝓝[>] (0:ℝ)) (𝓝 (-(abs κ)^3)) := by
  refine ⟨fun he ↦ second_variation_at_cutoff (abs_pos.mpr hn) he,?_⟩
  have h : ContinuousAt (fun ε : ℝ ↦ -(abs κ)^3/(1+(abs κ)*ε)) 0 := by fun_prop (disch := norm_num)
  have H := h.continuousWithinAt (s:=Ioi 0)
  change Tendsto _ _ (𝓝 (-(abs κ)^3/(1+(abs κ)*0))) at H
  simpa using H

#print axioms wavy_symbol
end AdS5CFT4.Localization.WavyLine
