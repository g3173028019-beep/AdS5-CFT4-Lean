import AdS5CFT4.Gauge.SmoothSpacetime
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Actual compact-support first variation on R⁴

The action of an unrestricted background need not be finite. We integrate the
*relative first-variation density* against physical Lebesgue volume instead.
Smooth variations have compactly supported entries; no boundary-vanishing
axiom, compactification, falloff of the background, or background field equation
is used for the off-shell calculation. -/
namespace AdS5CFT4.Gauge
noncomputable section
open MeasureTheory
open scoped ContDiff BigOperators
variable {N : ℕ}

def IsTest (a : Bosons N Smooth) := ∀ j r s, HasCompactSupport (a j r s).val
def integralR4 (f : Smooth) : ℂ := ∫ x : Point, f.val x
def constField (z : ℂ) : Smooth := algebraMap ℂ Smooth z

theorem smooth_integrable {f : Smooth} (hf : HasCompactSupport f.val) : Integrable f.val :=
  (show ContDiff ℝ ∞ f.val from f.property).continuous.integrable_of_hasCompactSupport hf

private theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → Smooth) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := map_sum smoothAlgebra.toSubalgebra.val f s

private theorem sum_support {ι : Type*} (s : Finset ι) (f : ι → Smooth)
    (hf : ∀ i ∈ s, HasCompactSupport (f i).val) : HasCompactSupport (∑ i ∈ s, f i).val := by
  rw [sum_val]; exact HasCompactSupport.finset_sum hf

private theorem integral_sumC {ι : Type*} (s : Finset ι) (f : ι → Smooth)
    (hf : ∀ i ∈ s, HasCompactSupport (f i).val) :
    integralR4 (∑ i ∈ s, f i) = ∑ i ∈ s, integralR4 (f i) := by
  simp only [integralR4, sum_val, Finset.sum_apply]
  exact integral_finsetSum _ (fun i hi => smooth_integrable (hf i hi))

theorem integralR4_const_mul (c : ℂ) (f : Smooth) :
    integralR4 (constField c*f) = c*integralR4 f := by
  change (∫ x : Point, c * f.val x) = _; exact integral_const_mul c f.val

theorem pair_test_support (X Y : Colour N Smooth) (h : ∀ r s, HasCompactSupport (Y r s).val) :
    HasCompactSupport (pair X Y).val := by
  change HasCompactSupport (∑ r, ∑ s, X r s * Y s r).val
  apply sum_support; intro r _
  apply sum_support; intro s _
  exact (h s r).mul_left

theorem direction_test_support (μ : Space) (f : Smooth) (hf : HasCompactSupport f.val) :
    HasCompactSupport (smoothD μ f).val := hf.fderiv_apply (𝕜 := ℝ) (direction μ)

theorem direction_integral_zero (μ : Space) (f : Smooth) (hf : HasCompactSupport f.val) :
    integralR4 (smoothD μ f) = 0 := by
  have hd := smooth_integrable (direction_test_support μ f hf)
  change Integrable (fun x : Point => fderiv ℝ f.val x (direction μ)) at hd
  have F : ContDiff ℝ ∞ f.val := f.property
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Point)) (f := fun _ : Point => (1:ℂ)) (g := f.val) (v := direction μ)
    (by simp) (by simpa using hd) (by simpa using smooth_integrable hf)
    (fun _ _ => differentiableAt_const _) (fun x _ => F.differentiable (by simp) x)
  simpa [integralR4, smoothD, directional] using h

private theorem baseSupport (i : Label) (f : Smooth) (hf : HasCompactSupport f.val) :
    HasCompactSupport (baseD continuum i f).val := by
  cases i with
  | inl μ => exact direction_test_support μ f hf
  | inr I => exact HasCompactSupport.zero

private theorem baseIntegral (i : Label) (f : Smooth) (hf : HasCompactSupport f.val) :
    integralR4 (baseD continuum i f) = 0 := by
  cases i with
  | inl μ => exact direction_integral_zero μ f hf
  | inr I => simp [baseD, integralR4]

/-- Physical constant metric and coupling, arbitrary (not necessarily on shell)
background. Every term of the surface integral vanishes at infinity. -/
theorem integral_boundary_zero (k : ℂ) (w : Label → ℂ) (C a : Bosons N Smooth) (ha : IsTest a) :
    integralR4 (boundary continuum (constField k) (fun j => constField (w j)) C a) = 0 := by
  let f (i j : Label) := pair (tensor continuum C i j) (a j)
  have hf (i j) : HasCompactSupport (f i j).val := pair_test_support _ _ (ha j)
  let g (i j : Label) := constField (w i*w j) * baseD continuum i (f i j)
  have hg (i j) : HasCompactSupport (g i j).val := (baseSupport i _ (hf i j)).mul_left
  change integralR4 ((4*constField k) * ∑ i, ∑ j, constField (w i)*constField (w j)*baseD continuum i (f i j)) = 0
  have kc : 4*constField k = constField (4*k) := by apply Subtype.ext; funext x; rfl
  rw [kc, integralR4_const_mul]
  simp only [show ∀ i j, constField (w i)*constField (w j)*baseD continuum i (f i j) = g i j by
    intro i j; simp [g, constField]]
  rw [integral_sumC _ _ (fun i _ => sum_support _ _ (fun j _ => hg i j))]
  simp only [integral_sumC _ _ (fun j _ => hg _ j), g, integralR4_const_mul, baseIntegral _ _ (hf _ _),
    mul_zero, Finset.sum_const_zero]

private theorem compact_boundary (k : Smooth) (w : Label → Smooth) (C a : Bosons N Smooth)
    (ha : IsTest a) : HasCompactSupport (boundary continuum k w C a).val := by
  apply HasCompactSupport.mul_left
  apply sum_support; intro i _
  apply sum_support; intro j _
  exact (baseSupport i _ (pair_test_support _ _ (ha j))).mul_left

theorem compact_bulk (k : Smooth) (w : Label → Smooth) (C a : Bosons N Smooth)
    (ha : IsTest a) : HasCompactSupport (bulk continuum k w C a).val := by
  apply HasCompactSupport.mul_left
  apply sum_support; intro j _
  exact (pair_test_support _ _ (ha j)).mul_left

/-- Actual Lebesgue integral, with a proved zero boundary term, for all smooth
compactly supported variations and unrestricted smooth backgrounds on R⁴. -/
theorem continuum_first_variation (k : ℂ) (w : Label → ℂ) (C a : Bosons N Smooth)
    (ha : IsTest a) :
    integralR4 (firstDensity continuum (constField k) (fun j => constField (w j)) C a) =
      -integralR4 (bulk continuum (constField k) (fun j => constField (w j)) C a) := by
  let W := fun j => constField (w j)
  let b := boundary continuum (constField k) W C a
  let e := bulk continuum (constField k) W C a
  rw [first_variation]
  change (∫ x : Point, b.val x - e.val x) = -(∫ x : Point, e.val x)
  rw [integral_sub (smooth_integrable (compact_boundary _ _ _ _ ha))
    (smooth_integrable (compact_bulk _ _ _ _ ha))]
  have h : (∫ x : Point, b.val x) = 0 := integral_boundary_zero k w C a ha
  rw [h, zero_sub]

#print axioms continuum_first_variation
#print axioms integral_boundary_zero
end
end AdS5CFT4.Gauge
