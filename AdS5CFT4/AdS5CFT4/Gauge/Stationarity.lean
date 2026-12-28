import AdS5CFT4.Gauge.CompactVariation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Converse Euler–Lagrange theorem on four-dimensional spacetime

Distributional testing is with actual real smooth compact bumps and individual
colour matrix entries; continuity upgrades vanishing a.e. to pointwise equality.
We first take all complexified variations. This does not assert the existence
of solutions, or use an action evaluated on infinite-volume backgrounds. -/
namespace AdS5CFT4.Gauge
noncomputable section
open MeasureTheory
open scoped ContDiff
variable {N : ℕ}

private def probe (j : Label) (r s : Fin N) (f : Smooth) : Bosons N Smooth :=
  fun i => if i = j then Matrix.single s r f else 0

private theorem test_probe (j : Label) (r s : Fin N) (f : Smooth)
    (hf : HasCompactSupport f.val) : IsTest (probe j r s f) := by
  intro i u v
  by_cases hij : i = j
  · subst i
    by_cases h : s=u ∧ r=v
    · simpa [probe, Matrix.single_apply, h] using hf
    · simpa [probe, Matrix.single_apply, h] using (HasCompactSupport.zero : HasCompactSupport (0 : Point → ℂ))
  · simpa [probe, hij] using (HasCompactSupport.zero : HasCompactSupport (0 : Point → ℂ))

private theorem pair_single (X : Colour N Smooth) (r s : Fin N) (f : Smooth) :
    pair X (Matrix.single s r f) = f * X r s := by
  rw [pair_symm, pair, Matrix.trace_single_mul]; rfl

private theorem bulk_probe (k : ℂ) (w : Label → ℂ) (C : Bosons N Smooth)
    (j : Label) (r s : Fin N) (f : Smooth) :
    bulk continuum (constField k) (fun i => constField (w i)) C (probe j r s f) =
      constField (4*k*w j) * (f * euler continuum (fun i => constField (w i)) C j r s) := by
  have z (i : Label) (h : i ≠ j) : pair (euler continuum (fun i => constField (w i)) C i)
      (probe j r s f i) = 0 := by simp [probe, h, pair]
  rw [bulk, Finset.sum_eq_single j]
  · simp only [probe, ↓reduceIte, pair_single]
    apply Subtype.ext; funext x
    change 4*k*((w j)*(f.val x*(euler continuum (fun i => constField (w i)) C j r s).val x)) =
      (4*k*w j)*(f.val x*(euler continuum (fun i => constField (w i)) C j r s).val x)
    ring
  · intro i _ hij; rw [z i hij, mul_zero]
  · simp

/-- Every complexified bosonic Euler equation follows pointwise from stationary
compact variations. Metric weights include (−,+,+,+) and (+,+,+,+); their
nonvanishing, not their signs, is what matters for this equivalence. -/
theorem stationary_iff_euler (k : ℂ) (hk : k ≠ 0) (w : Label → ℂ) (hw : ∀ j, w j ≠ 0)
    (C : Bosons N Smooth) :
    (∀ a : Bosons N Smooth, IsTest a →
      integralR4 (firstDensity continuum (constField k) (fun i => constField (w i)) C a) = 0) ↔
    ∀ j, euler continuum (fun i => constField (w i)) C j = 0 := by
  constructor
  · intro H j
    apply Matrix.ext; intro r s
    let E : Smooth := euler continuum (fun i => constField (w i)) C j r s
    have ec : Continuous E.val := (show ContDiff ℝ ∞ E.val from E.property).continuous
    have ae : ∀ᵐ x ∂(volume : Measure Point), E.val x = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ec.locallyIntegrable
      intro φ hs hc
      let t : Smooth := ⟨fun x => (φ x : ℂ), Complex.ofRealCLM.contDiff.comp hs⟩
      have ht : HasCompactSupport t.val := hc.comp_left (g := Complex.ofReal) rfl
      have A := H (probe j r s t) (test_probe j r s t ht)
      rw [continuum_first_variation k w C _ (test_probe j r s t ht), neg_eq_zero,
        bulk_probe] at A
      change (∫ x : Point, (4*k*w j) * (↑(φ x)*E.val x)) = 0 at A
      rw [integral_const_mul] at A
      have c : 4*k*w j ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hk) (hw j)
      have z := (mul_eq_zero.mp A).resolve_left c
      simpa only [Complex.real_smul] using z
    apply Subtype.ext
    exact Measure.eq_of_ae_eq ae ec continuous_zero
  · intro H a ha
    rw [continuum_first_variation k w C a ha]
    simp [bulk, H, pair, integralR4]

#print axioms stationary_iff_euler
end
end AdS5CFT4.Gauge
