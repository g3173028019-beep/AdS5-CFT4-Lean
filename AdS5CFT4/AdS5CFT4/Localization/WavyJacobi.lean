import AdS5CFT4.Localization.WavyLine

/-! # No trial-profile assumption: global Dirichlet minimum of the Jacobi mode
A ground-state completion writes the difference from the endpoint action as
a literal nonnegative integral. Comparison is among real C¹ radial profiles
with the same physical UV source, finite quadratic energy, and decay in the
interior; no first-order or second-order equation is assumed on competitors. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WavyLine

def logarithmicSlope (k z : ℝ) := -k^2*z/(1+k*z)
def comparisonFlux (k z : ℝ) := -k^2/(z*(1+k*z))
def competitorEnergy (k : ℝ) (g d : ℝ → ℝ) (z : ℝ) := ((k*g z)^2+(d z)^2)/z^2
def excess (k : ℝ) (g d : ℝ → ℝ) (z : ℝ) := (d z-logarithmicSlope k z*g z)^2/z^2

theorem comparison_deriv {k z : ℝ} (hk : 0<k) (hz : 0<z) {g d : ℝ → ℝ}
    (hg : HasDerivAt g (d z) z) :
    HasDerivAt (fun t ↦ comparisonFlux k t*(g t)^2)
      (competitorEnergy k g d z-excess k g d z) z := by
  have h := hasDerivAt_id' z
  have H := ((hasDerivAt_const z (-k^2)).div (h.fun_mul ((h.const_mul k).const_add 1))
    (show z*(1+k*z)≠0 by positivity)).fun_mul (hg.fun_pow 2)
  apply H.congr_deriv
  unfold competitorEnergy excess logarithmicSlope
  simp only [Pi.div_apply]
  field_simp [hz.ne',(show 1+k*z≠0 by positivity)] <;> ring

theorem excess_bound {k z : ℝ} (hk : 0<k) (hz : 0<z) (g d : ℝ → ℝ) :
    0≤excess k g d z ∧ excess k g d z ≤ 2*competitorEnergy k g d z := by
  have dp : 0<1+k*z := by positivity
  have lo : -k ≤ logarithmicSlope k z := by
    unfold logarithmicSlope;rw [le_div_iff₀ dp];nlinarith
  have hi : logarithmicSlope k z ≤ k := by
    unfold logarithmicSlope;rw [div_le_iff₀ dp]; nlinarith [mul_pos (sq_pos_of_pos hk) hz]
  have b := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)
  unfold excess competitorEnergy
  constructor
  · positivity
  · rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [sq_nonneg (d z+logarithmicSlope k z*g z),
      mul_nonneg b (sq_nonneg (g z))]

theorem comparison_decay {k : ℝ} (hk : 0<k) : Tendsto (comparisonFlux k) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ ↦ 1+k*z) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hk)
  have ht := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).mul (tendsto_inv_atTop_zero.comp h)).const_mul (-k^2)
  change Tendsto (fun z ↦ comparisonFlux k z) _ _
  simpa [comparisonFlux,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using ht

theorem radial_decay {k : ℝ} (hk : 0<k) (ε : ℝ) : Tendsto (radial k ε) atTop (𝓝 0) := by
  have l0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have l1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have l := (l0.add (l1.const_mul k)).div_const (base k ε)
  simp only [mul_zero,add_zero,zero_div] at l
  exact l.congr (fun z ↦ by simp [radial,base];ring)

/-- The exact (not just nonnegative) difference for every finite-energy C¹ profile. -/
theorem minimizing_identity {k ε : ℝ} (hk : 0<k) (he : 0<ε) {g d : ℝ→ℝ}
    (hd : ∀ z, HasDerivAt g (d z) z) (cd : Continuous d)
    (src : g ε=1) (decay : Tendsto g atTop (𝓝 0))
    (finite : IntegrableOn (competitorEnergy k g d) (Ioi ε)) :
    (∫ z in Ioi ε, competitorEnergy k g d z) =
      k^2/(ε*(1+k*ε))+(∫ z in Ioi ε, excess k g d z) := by
  have C : Continuous g := continuous_iff_continuousAt.mpr (fun z ↦ (hd z).continuousAt)
  have ir : IntegrableOn (excess k g d) (Ioi ε) := by
    apply (finite.const_mul 2).mono'
    · apply Measurable.aestronglyMeasurable
      unfold excess logarithmicSlope;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
      obtain ⟨h1,h2⟩ := excess_bound hk (he.trans hz) g d
      simpa only [Real.norm_eq_abs,abs_of_nonneg h1] using h2
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=ε)
    (fun z hz ↦ comparison_deriv hk (he.trans_le hz) (hd z))
    (finite.sub ir) ((comparison_decay hk).mul (decay.pow 2))
  rw [integral_sub finite ir] at H
  simp only [zero_mul,zero_sub,src,one_pow,mul_one,comparisonFlux,neg_div,neg_neg] at H
  linarith

/-- The normalized explicit Jacobi radial branch attains the bound. -/
theorem radial_minimizes {k ε : ℝ} (hk : 0<k) (he : 0<ε) {g d : ℝ→ℝ}
    (hd : ∀ z, HasDerivAt g (d z) z) (cd : Continuous d)
    (src : g ε=1) (decay : Tendsto g atTop (𝓝 0))
    (finite : IntegrableOn (competitorEnergy k g d) (Ioi ε)) :
    (∫ z in Ioi ε, energy k ε z) ≤ ∫ z in Ioi ε, competitorEnergy k g d z := by
  rw [(energy_integral hk he).2,minimizing_identity hk he hd cd src decay finite]
  apply le_add_of_nonneg_right;apply integral_nonneg
  intro z;unfold excess;positivity

#print axioms radial_minimizes
end AdS5CFT4.Localization.WavyLine
