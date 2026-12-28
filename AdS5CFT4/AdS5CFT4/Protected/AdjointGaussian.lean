import AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Independent complex Gaussian entries, not diagonal eigenvalue oscillators
Only the single complex coordinate γ = exp(-|z|²)d²z/π and its proved moments
are imported from the older project. Tensorize over *all ordered matrix entries*, including
both off-diagonal coordinates independently. The coefficient formula below is valid for
any finite index type and has no gauge- or spacetime-specific hypothesis. -/

noncomputable section

namespace AdS5CFT4.Protected.Gaussian

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Classical
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_integrable bare_overlap)
variable {ι : Type*} [Fintype ι]

def ensemble (ι : Type*) [Fintype ι] : Measure (ι → ℂ) := Measure.pi (fun _ : ι => μ)

instance : IsProbabilityMeasure (ensemble ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : ι => μ)))

def wave (d : ι →₀ ℕ) (X : ι → ℂ) : ℂ := ∏ i, X i ^ d i
def multiplicity (d : ι →₀ ℕ) : ℕ := ∏ i, (d i).factorial

theorem wave_factor (d e : ι →₀ ℕ) (X : ι → ℂ) :
    conj (wave d X)*wave e X = ∏ i, bare (d i) (e i) (X i) := by
  rw [wave, wave, map_prod, ← Finset.prod_mul_distrib]
  rfl

theorem integrable_wave (d e : ι →₀ ℕ) :
    Integrable (fun X => conj (wave d X)*wave e X) (ensemble ι) := by
  simp_rw [wave_factor]
  exact Integrable.fintype_prod_dep (fun i => bare_integrable (d i) (e i))

theorem wave_moment (d e : ι →₀ ℕ) :
    (∫ X, conj (wave d X)*wave e X ∂ensemble ι) =
        if d = e then (multiplicity d:ℂ) else 0 := by
  classical
  simp_rw [wave_factor]
  rw [ensemble, integral_fintype_prod_eq_prod]
  simp_rw [bare_overlap]
  by_cases h : d=e
  · subst e
    simp [multiplicity]
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ e i := by
      by_contra! e
      exact h (Finsupp.ext e)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def inner (F G : MvPolynomial ι ℂ) : ℂ :=
  ∫ X, conj (eval X F) * eval X G ∂ensemble ι

theorem eval_waves (F : MvPolynomial ι ℂ) (X : ι → ℂ) :
    eval X F = ∑ d ∈ F.support, F.coeff d * wave d X := by
  conv_lhs => rw [← F.support_sum_monomial_coeff, map_sum]
  simp [eval_monomial, wave, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private def summand (F G : MvPolynomial ι ℂ) (d e : ι →₀ ℕ) (X : ι → ℂ) : ℂ :=
  (conj (F.coeff d)*G.coeff e)*(conj (wave d X)*wave e X)

private theorem expand_pair (F G : MvPolynomial ι ℂ) (X : ι → ℂ) :
    conj (eval X F) * eval X G = ∑ d ∈ F.support, ∑ e ∈ G.support, summand F G d e X := by
  rw [eval_waves, eval_waves, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by unfold summand; ring

private theorem good (F G : MvPolynomial ι ℂ) (d e : ι →₀ ℕ) :
    Integrable (summand F G d e) (ensemble ι) := (integrable_wave d e).const_mul _

theorem integrable_pair (F G : MvPolynomial ι ℂ) :
    Integrable (fun X => conj (eval X F)*eval X G) (ensemble ι) := by
  simp_rw [expand_pair]
  exact integrable_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => good F G d e))

/-- The exact integral of two arbitrary polynomial observables, retaining every repeated color. -/
theorem inner_coeff (F G : MvPolynomial ι ℂ) :
    inner F G = ∑ d ∈ F.support, conj (F.coeff d)*G.coeff d*(multiplicity d:ℂ) := by
  classical
  simp_rw [inner, expand_pair]
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => good F G d e))]
  simp_rw [integral_finsetSum _ (fun e _ => good F G _ e), summand, integral_const_mul, wave_moment]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ h
    simp [Ne.symm h]
  · intro h
    simp [notMem_support_iff.mp h]

theorem inner_norm (F : MvPolynomial ι ℂ) :
    inner F F = ((∑ d ∈ F.support, ‖F.coeff d‖^2*(multiplicity d:ℝ)):ℝ) := by
  rw [inner_coeff, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm (conj (F.coeff d)) (F.coeff d), Complex.mul_conj', Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]

theorem self_pos (F : MvPolynomial ι ℂ) (h : F ≠ 0) : 0 < (inner F F).re := by
  rw [inner_norm, Complex.ofReal_re]
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero h
  apply Finset.sum_pos' (fun _ _ => by positivity)
  refine ⟨d, mem_support_iff.mpr hd, mul_pos (pow_pos (norm_pos_iff.mpr hd) _) ?_⟩
  exact_mod_cast Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => Nat.factorial_pos (d i))

theorem inner_self_zero_iff (F : MvPolynomial ι ℂ) : inner F F = 0 ↔ F = 0 := by
  constructor
  · intro h
    by_contra q
    simpa [h] using self_pos F q
  · rintro rfl
    simp [inner_coeff]

end AdS5CFT4.Protected.Gaussian
#print axioms AdS5CFT4.Protected.Gaussian.wave_moment
#print axioms AdS5CFT4.Protected.Gaussian.inner_coeff
#print axioms AdS5CFT4.Protected.Gaussian.inner_self_zero_iff
