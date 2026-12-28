import AdS5CFT4.Gauge.Stationarity
import AdS5CFT4.Gauge.RealForm

/-! # Testing the Euler equations using only the compact real tangent space

Matrix-unit variation of a complex field is useful algebraically but is not
itself necessarily tangent to U(N). A compactly supported matrix variation
is here decomposed explicitly into a pair of compact anti-Hermitian ones,
using the linearity of the *integrated* Euler pairing. Thus the variational
equivalence tests only variations in the physical real form, even though the
matrix Euler equations are packaged in complex matrices. -/
namespace AdS5CFT4.Gauge
noncomputable section
open MeasureTheory
open scoped ContDiff Matrix
variable {N : ℕ}

private def skewPiece (a : Bosons N Smooth) : Bosons N Smooth := fun j => a j - (a j)ᴴ
private def imagPiece (a : Bosons N Smooth) : Bosons N Smooth := fun j => phase • (a j + (a j)ᴴ)

private theorem skewPiece_compact (a : Bosons N Smooth) : isCompact (skewPiece a) := by
  intro i
  simp only [skewPiece, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]

private theorem imagPiece_compact (a : Bosons N Smooth) : isCompact (imagPiece a) := by
  apply compact_of_hermitian (fun j => a j + (a j)ᴴ)
  intro i; simp [Matrix.conjTranspose_add, add_comm]

private theorem test_dagger (a : Bosons N Smooth) (ha : IsTest a) (j : Label) (r s : Fin N) :
    HasCompactSupport (((a j)ᴴ r s).val) := by
  exact (ha j s r).comp_left (g := (star : ℂ → ℂ)) (star_zero ℂ)

private theorem skewPiece_test (a : Bosons N Smooth) (ha : IsTest a) : IsTest (skewPiece a) := by
  intro j r s; exact (ha j r s).sub (test_dagger a ha j r s)

private theorem imagPiece_test (a : Bosons N Smooth) (ha : IsTest a) : IsTest (imagPiece a) := by
  intro j r s; exact ((ha j r s).add (test_dagger a ha j r s)).mul_left

private theorem real_test_decomposition (a : Bosons N Smooth) :
    (fun j => a j + a j) = (fun j => skewPiece a j + constField Complex.I • imagPiece a j) := by
  have hi : constField Complex.I * phase = 1 := by
    apply Subtype.ext; funext x; change Complex.I*(-Complex.I) = 1; simp
  funext j
  simp only [skewPiece, imagPiece, smul_smul, hi, one_smul]; abel

private theorem bulk_add {R : Type*} [CommRing R] (p : Chart R) (k : R) (w : Label → R)
    (C a b : Bosons N R) :
    bulk p k w C (fun j => a j + b j) = bulk p k w C a + bulk p k w C b := by
  simp [bulk, pair_add_right, mul_add, Finset.sum_add_distrib]

private theorem bulk_scale {R : Type*} [CommRing R] (p : Chart R) (k : R) (w : Label → R)
    (C a : Bosons N R) (t : R) :
    bulk p k w C (fun j => t • a j) = t * bulk p k w C a := by
  simp only [bulk, pair_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem integral_add_test (f g : Smooth) (hf : HasCompactSupport f.val)
    (hg : HasCompactSupport g.val) :
    integralR4 (f+g) = integralR4 f + integralR4 g := by
  exact integral_add (smooth_integrable hf) (smooth_integrable hg)

/-- Only smooth anti-Hermitian compact variations need be tested. On real-form
backgrounds these are exactly the variations tangent to the physical bosonic
fields; there is no use of a complexified variation as an additional premise. -/
theorem compact_stationary_iff_euler (k : ℂ) (hk : k ≠ 0) (w : Label → ℂ) (hw : ∀ j, w j ≠ 0)
    (C : Bosons N Smooth) :
    (∀ a : Bosons N Smooth, IsTest a → isCompact a →
      integralR4 (firstDensity continuum (constField k) (fun i => constField (w i)) C a) = 0) ↔
    ∀ j, euler continuum (fun i => constField (w i)) C j = 0 := by
  let k' := constField k
  let w' := fun i => constField (w i)
  constructor
  · intro H
    apply (stationary_iff_euler k hk w hw C).mp
    intro a ha
    have zeroBulk (b : Bosons N Smooth) (ht : IsTest b) (hc : isCompact b) :
        integralR4 (bulk continuum k' w' C b) = 0 := by
      have hh := H b ht hc
      rw [continuum_first_variation k w C b ht, neg_eq_zero] at hh
      exact hh
    let z := skewPiece a
    let y := imagPiece a
    have hz := zeroBulk z (skewPiece_test a ha) (skewPiece_compact a)
    have hy := zeroBulk y (imagPiece_test a ha) (imagPiece_compact a)
    have h := congrArg (fun b => integralR4 (bulk continuum k' w' C b)) (real_test_decomposition a)
    change integralR4 (bulk continuum k' w' C (fun j => a j+a j)) =
      integralR4 (bulk continuum k' w' C (fun j => z j+constField Complex.I • y j)) at h
    rw [bulk_add, bulk_add, bulk_scale] at h
    rw [integral_add_test _ _ (compact_bulk _ _ _ _ ha) (compact_bulk _ _ _ _ ha),
      integral_add_test _ _ (compact_bulk _ _ _ _ (skewPiece_test a ha))
        ((compact_bulk _ _ _ _ (imagPiece_test a ha)).mul_left), integralR4_const_mul,
      hz, hy, mul_zero, add_zero] at h
    rw [continuum_first_variation k w _ _ ha, neg_eq_zero]
    change integralR4 (bulk continuum k' w' C a) = 0
    exact (mul_eq_zero.mp (by simpa only [two_mul] using h :
      2 * integralR4 (bulk continuum k' w' C a) = 0)).resolve_left (by norm_num)
  · intro H a ha _; exact (stationary_iff_euler k hk w hw C).mpr H a ha

#print axioms compact_stationary_iff_euler
end
end AdS5CFT4.Gauge
