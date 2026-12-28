import AdS5CFT4.Localization.Planar
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Absolutely convergent contour generating function of the original Laguerre sum
Both exponential and negative binomial indices are absolutely controlled on
every radius strictly smaller than one; the actual Fourier coefficient is
extracted subsequently. -/
open Real Complex Finset Filter
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.HighWinding
def genTerm (c : ℝ) (z : ℂ) (p : ℕ×ℕ) : ℂ :=
  ((c:ℂ)^p.1/p.1.factorial) * ((p.2+p.1+1).choose (p.1+1):ℂ) * z^(p.1+p.2)
def genMajor (c r : ℝ) (p : ℕ×ℕ) : ℝ :=
  (c^p.1/p.1.factorial) * ((p.2+p.1+1).choose (p.1+1):ℝ) * r^(p.1+p.2)
theorem genMajor_nonneg {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (p : ℕ×ℕ) :
    0≤genMajor c r p := by unfold genMajor; positivity
private theorem rowR (c : ℝ) {r : ℝ} (hr : 0≤r) (hr' : r<1) (m : ℕ) :
    HasSum (fun j : ℕ ↦ genMajor c r (m,j))
      ((c*r)^m/m.factorial/(1-r)^(m+2)) := by
  have H := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) (m+1)
    (r:=r) (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  convert H.mul_left (c^m/m.factorial*r^m) using 1
  · ext j
    simp only [genMajor]
    rw [pow_add,show j+m+1=j+(m+1) by omega]
    ring
  · rw [mul_pow];ring
theorem major_summable {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (hr' : r<1) :
    Summable (genMajor c r) := by
  rw [summable_prod_of_nonneg (genMajor_nonneg hc hr)]
  refine ⟨fun m ↦ (rowR c hr hr' m).summable,?_⟩
  have E (m : ℕ) : (∑' j, genMajor c r (m,j))=
      (1-r)⁻¹^2 * ((c*r/(1-r))^m/m.factorial) := by
    rw [(rowR c hr hr' m).tsum_eq,pow_add,div_pow,inv_pow]
    field_simp [show 1-r≠0 by linarith]
  simp_rw [E]
  exact (Real.summable_pow_div_factorial _).mul_left _
theorem term_norm (c : ℝ) (hc : 0≤c) (z : ℂ) (p : ℕ×ℕ) :
    ‖genTerm c z p‖=genMajor c ‖z‖ p := by
  simp only [genTerm,genMajor,norm_mul,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hc,Complex.norm_natCast]
theorem term_summable {c : ℝ} (hc : 0≤c) {z : ℂ} (hz : ‖z‖<1) :
    Summable (genTerm c z) := by
  apply Summable.of_norm_bounded (major_summable hc (norm_nonneg z) hz)
  intro p; rw [term_norm c hc]
private theorem rowC (c : ℝ) {z : ℂ} (hz : ‖z‖<1) (m : ℕ) :
    HasSum (fun j : ℕ ↦ genTerm c z (m,j))
      (((c:ℂ)*z)^m/m.factorial/(1-z)^(m+2)) := by
  have H := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℂ) (m+1) hz
  convert H.mul_left ((c:ℂ)^m/m.factorial*z^m) using 1
  · ext j
    simp only [genTerm]
    rw [pow_add,show j+m+1=j+(m+1) by omega]
    ring
  · rw [mul_pow];ring
theorem generating {c : ℝ} (hc : 0≤c) {z : ℂ} (hz : ‖z‖<1) :
    (∑' p, genTerm c z p) = (1-z)⁻¹^2 * Complex.exp ((c:ℂ)*z/(1-z)) := by
  have Z : 1-z≠0 := by
    intro h; have e : z=1 := by linear_combination -h
    simp [e] at hz
  rw [(term_summable hc hz).tsum_prod]
  have E (m : ℕ) : (∑' j, genTerm c z (m,j))=
      (1-z)⁻¹^2 * ((((c:ℂ)*z/(1-z)))^m/m.factorial) := by
    rw [(rowC c hz m).tsum_eq,pow_add,div_pow,inv_pow]
    field_simp [Z]
  simp_rw [E]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((c:ℂ)*z/(1-z))).tsum_eq]
  rw [Complex.exp_eq_exp_ℂ]
#print axioms generating
end AdS5CFT4.Localization.HighWinding
