import AdS5CFT4.SUSY.Lorentz
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Completeness and phase redundancy of real massless spinor helicity
The spinor is constructed even at the excluded pole of the usual northern
chart. The null condition is in the project's (-+++) metric. On any nonzero
fiber the *only* redundancy of the actual Hermitian four-momentum is U(1).
-/
noncomputable section
namespace AdS5CFT4.SUSY
open scoped Matrix

private def northSpinor (p : FourMomentum) (t : ℝ) : Weyl :=
  ![⟨t,0⟩, ⟨p.x / t, p.y / t⟩]

private theorem north_chart (p : FourMomentum) (hs : p.square = 0) (h : 0 < p.E + p.z) :
    realMomentum (northSpinor p (Real.sqrt (p.E + p.z))) = p := by
  let t := Real.sqrt (p.E + p.z)
  have ht : t ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have ht2 : t*t = p.E + p.z := Real.mul_self_sqrt h.le
  have hxy : p.x*p.x + p.y*p.y = (p.E-p.z)*(p.E+p.z) := by
    unfold FourMomentum.square at hs; nlinarith
  have hsum : p.x/t*(p.x/t) + p.y/t*(p.y/t) = p.E-p.z := by
    field_simp [ht]
    nlinarith only [hxy, congrArg (fun z : ℝ ↦ (p.E-p.z)*z) ht2]
  change realMomentum (northSpinor p t) = p
  ext <;> simp [realMomentum, northSpinor, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, ht2, hsum] <;> field_simp [ht]

/-- No nonphysical Minkowski vectors or additional positive-energy momenta
are omitted by the spinor parameterization. -/
theorem realMomentum_range (p : FourMomentum) :
    (∃ u : Weyl, realMomentum u = p) ↔ 0 ≤ p.E ∧ p.square = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨realMomentum_future _, realMomentum_null _⟩
  · rintro ⟨hE, hs⟩
    by_cases h : 0 < p.E+p.z
    · exact ⟨_, north_chart _ hs h⟩
    have hq := hs
    unfold FourMomentum.square at hq
    have hzero : p.E + p.z = 0 := by nlinarith [sq_nonneg p.x, sq_nonneg p.y]
    have hm : (p.E-p.z)*(p.E+p.z) = 0 := by rw [hzero, mul_zero]
    have hx : p.x = 0 := by nlinarith [sq_nonneg p.y, sq_nonneg p.x]
    have hy : p.y = 0 := by nlinarith [sq_nonneg p.y]
    have ht := Real.mul_self_sqrt (show 0 ≤ p.E-p.z by linarith)
    refine ⟨![(0:ℂ), (Real.sqrt (p.E-p.z) : ℂ)], ?_⟩
    ext <;> simp [realMomentum, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, hx, hy, ht] <;> linarith

/-- Any two spinors over the same nonzero real momentum differ by one unique
unit complex scalar, not just by some arbitrary complex `GL(1)` rescaling. -/
theorem realMomentum_phase_unique (u v : Weyl) (hu : u ≠ 0) (h : realMomentum u = realMomentum v) :
    ∃! c : ℂ, c * star c = 1 ∧ v = c • u := by
  have hex : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  obtain ⟨i, hi⟩ := hex
  have hm := congrArg pauli h
  rw [realMomentum_pauli, realMomentum_pauli] at hm
  have eqM (j k : Fin 2) : u j * star (u k) = v j * star (v k) :=
    congrFun (congrFun hm j) k
  have hv : v i ≠ 0 := by
    intro hv
    exact (mul_ne_zero hi (star_ne_zero.mpr hi)) (by simpa [hv] using eqM i i)
  refine ⟨v i / u i, ⟨?_, ?_⟩, ?_⟩
  · rw [star_div₀]
    field_simp [hi, star_ne_zero.mpr hi]
    exact (eqM i i).symm
  · funext j
    change v j = (v i / u i) * u j
    apply (mul_right_cancel₀ (star_ne_zero.mpr hv))
    rw [← eqM j i]
    field_simp [hi]
    linear_combination (u j) * (eqM i i)
  · rintro c ⟨_, hc⟩
    apply (eq_div_iff hi).2
    exact (congrFun hc i).symm

#print axioms realMomentum_range
#print axioms realMomentum_phase_unique
end AdS5CFT4.SUSY
