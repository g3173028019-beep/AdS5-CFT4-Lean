import AdS5CFT4.Localization.SphereYMFluxWeakBound
import AdS5CFT4.Localization.SphereYMFluxUnitExact
/-! # Physical subcritical sphere area: total first |q|=1 flux family
The bound includes *all* N positive and N negative unit labels and any
common lattice offset (including the parity-dependent half offset). It
does not control multi-flux sectors, their entropy, or the full DK transition. -/
noncomputable section
open Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.SphereYMHeat
theorem physical_area_pos (u : ℝ) : 0<compactArea u := by unfold compactArea;positivity
theorem physical_width_pos {N : ℕ} (hN : 0<N) (u : ℝ) :
    0<compactArea u/(2*(N:ℝ)) := by positivity [physical_area_pos u]
theorem unit_area_arg {N : ℕ} (hN : 0<N) (u : ℝ) (q : ℤ) (hq : q=1 ∨ q= -1) :
    unitFrequency (compactArea u/(2*N)) q^2=(N:ℝ)*weakLaguerreArg u := by
  rw [physical_frequency hN (physical_area_pos u)]
  unfold compactArea weakLaguerreArg
  rcases hq with rfl|rfl <;> norm_num <;> field_simp [pi_ne_zero,(cosh_pos u).ne'] <;> ring
theorem physical_unit_norm {N : ℕ} (hN : 0<N) (u off : ℝ) (q : ℤ) (hq : q=1 ∨ q= -1) :
    ‖unitFluxAverage N (physical_width_pos hN u) off q‖=
      |laguerreFlux N (weakLaguerreArg u)| := by
  rw [actual_unit_laguerre hN,unit_area_arg hN u q hq,norm_mul,AddCircle.fourier_apply,Circle.norm_coe,
    one_mul,Complex.norm_real,Real.norm_eq_abs,laguerreFlux]
  congr 1
  ring_nf
theorem physical_unit_bound {N : ℕ} (hN : 0<N) {u : ℝ} (hu : 0<u) (off : ℝ) (q : ℤ)
    (hq : q=1 ∨ q= -1) :
    ‖unitFluxAverage N (physical_width_pos hN u) off q‖≤
      weakRadius u/((N:ℝ)*(1-weakRadius u)^2)*Real.exp (-(N:ℝ)*weakFluxRate u) := by
  rw [physical_unit_norm hN u off q hq]
  exact actual_weak_bound hu hN
def familyRelative (N : ℕ) {A : ℝ} (hA : 0<A) (off : ℝ) : ℂ :=
  (N:ℂ)*(unitFluxAverage N hA off 1+unitFluxAverage N hA off (-1))
theorem family_bound {N : ℕ} (hN : 0<N) {u : ℝ} (hu : 0<u) (off : ℝ) :
    ‖familyRelative N (physical_width_pos hN u) off‖≤
      2*weakRadius u/(1-weakRadius u)^2*Real.exp (-(N:ℝ)*weakFluxRate u) := by
  have P := physical_unit_bound hN hu off 1 (Or.inl rfl)
  have Q := physical_unit_bound hN hu off (-1) (Or.inr rfl)
  have Z : (0:ℝ)<N := by exact_mod_cast hN
  unfold familyRelative
  rw [norm_mul,Complex.norm_natCast]
  calc _≤(N:ℝ)*(‖unitFluxAverage N (physical_width_pos hN u) off 1‖+
    ‖unitFluxAverage N (physical_width_pos hN u) off (-1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le ..) Z.le
    _≤(N:ℝ)*(2*(weakRadius u/((N:ℝ)*(1-weakRadius u)^2)*
        Real.exp (-(N:ℝ)*weakFluxRate u))) := by apply mul_le_mul_of_nonneg_left _ Z.le;linarith only [P,Q]
    _=_:=by field_simp [Z.ne'];ring
theorem family_suppression {u : ℝ} (hu : 0<u) (off : ℕ→ℝ) :
    Tendsto (fun N : ℕ ↦ if hN:0<N then ‖familyRelative N (physical_width_pos hN u) (off N)‖ else 0)
      atTop (𝓝 0) := by
  have H : Tendsto (fun N : ℕ ↦ 2*weakRadius u/(1-weakRadius u)^2*
      Real.exp (-(N:ℝ)*weakFluxRate u)) atTop (𝓝 0) := by
    have A := Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const_of_neg (neg_neg_of_pos (weak_rate_pos hu)))
    simpa only [mul_zero,neg_mul,mul_comm] using A.const_mul (2*weakRadius u/(1-weakRadius u)^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall (fun N ↦ by split_ifs <;> positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [dif_pos (by omega : 0<N)]
    exact family_bound (by omega) hu (off N)
#print axioms physical_unit_bound
#print axioms family_bound
#print axioms family_suppression
end AdS5CFT4.Localization.SphereYMHeat
