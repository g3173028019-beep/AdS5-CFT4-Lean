import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic

/-! # Compact non-Abelian heat kernels: actual polynomial Gaussian Poisson factors

The Weyl dimension and its Wilson-shift partner are finite alternants.
Each independent eigenvalue Fourier factor is an honest Schwartz function,
including polynomial insertions with arbitrary degree and positive heat time.
This establishes full one-dimensional Poisson summation, without formal
differentiation of a theta series.
-/
noncomputable section
open MeasureTheory Polynomial Finset Filter Real
open scoped SchwartzMap FourierTransform Topology ContDiff
namespace AdS5CFT4.Localization.SphereYMHeat

def polyHeat (a : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x * exp (-a*x^2)

theorem monomial_bound {a : ℝ} (ha : 0<a) (d : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x|^d * exp (-a*x^2) ≤ C := by
  refine ⟨max 1 ((d.factorial:ℝ)/a^d), ?_⟩
  intro x
  by_cases H : |x| ≤ 1
  · have B : |x|^d ≤ 1 := pow_le_one₀ (abs_nonneg _) H
    have E : exp (-a*x^2) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [mul_nonneg ha.le (sq_nonneg x)]
    exact (mul_le_one₀ B (exp_pos _).le E).trans (le_max_left _ _)
  · have H1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge H)
    have B : |x|^d ≤ |x|^(2*d) := by exact pow_le_pow_right₀ H1 (by omega)
    have Q := Real.pow_div_factorial_le_exp (x:=a*x^2) (mul_nonneg ha.le (sq_nonneg x)) d
    have F : (d.factorial:ℝ) > 0 := by positivity
    have A : a^d > 0 := by positivity
    rw [mul_pow, ← sq_abs x, ← pow_mul] at Q
    have S : |x|^(2*d) * exp (-a*x^2) ≤ (d.factorial:ℝ)/a^d := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ A, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
      rw [sq_abs] at Q
      have K := (div_le_iff₀ F).mp Q
      convert K using 1 <;> ring
    exact (mul_le_mul_of_nonneg_right B (exp_pos _).le).trans (S.trans (le_max_right _ _))

theorem poly_bound {a : ℝ} (ha : 0<a) (p : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x|^k * |polyHeat a p x| ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    refine ⟨C+D, fun x ↦ ?_⟩
    have H : polyHeat a (p+q) x = polyHeat a p x + polyHeat a q x := by simp only [polyHeat,eval_add,add_mul]
    rw [H]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg (abs_nonneg _) _)).trans (by rw [mul_add]; exact add_le_add (hC x) (hD x))
  | monomial d c =>
    obtain ⟨C,hC⟩ := monomial_bound ha (k+d)
    refine ⟨|c| * C, fun x ↦ ?_⟩
    simp only [polyHeat, eval_monomial, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
    calc
      _ = |c| * (|x|^(k+d)*exp (-a*x^2)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

def heatDerivative (a : ℝ) (p : ℝ[X]) : ℝ[X] := p.derivative - C (2*a)*X*p

theorem deriv_polyHeat (a : ℝ) (p : ℝ[X]) :
    deriv (polyHeat a p) = polyHeat a (heatDerivative a p) := by
  funext x
  have D := ((p.hasDerivAt x).mul ((((hasDerivAt_id' x).pow 2).const_mul (-a)).exp))
  change deriv (fun z : ℝ ↦ p.eval z * exp (-a*z^2)) x = _
  rw [show deriv (fun z : ℝ ↦ p.eval z * exp (-a*z^2)) x = _ from D.deriv]
  simp only [polyHeat, heatDerivative, eval_sub, eval_mul, eval_C, eval_X, Pi.pow_apply]
  ring

theorem iterated_polyHeat (a : ℝ) (p : ℝ[X]) (n : ℕ) :
    ∃ q : ℝ[X], iteratedDeriv n (polyHeat a p) = polyHeat a q := by
  induction n with
  | zero => exact ⟨p, iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨q,H⟩ := ih
    exact ⟨heatDerivative a q, by rw [iteratedDeriv_succ,H,deriv_polyHeat]⟩

def realSchwartz {a : ℝ} (ha : 0<a) (p : ℝ[X]) : 𝓢(ℝ,ℝ) where
  toFun := polyHeat a p
  smooth' := by
    unfold polyHeat
    have H : ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by simpa using p.contDiff_aeval (𝕜:=ℝ) ∞
    have G : ContDiff ℝ ∞ (fun x : ℝ ↦ exp (-a*x^2)) := by fun_prop
    exact H.mul G
  decay' k n := by
    obtain ⟨q,H⟩ := iterated_polyHeat a p n
    simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv,H] using poly_bound ha q k

def complexSchwartz {a : ℝ} (ha : 0<a) (p : ℝ[X]) : 𝓢(ℝ,ℂ) :=
  (realSchwartz ha p).postcompCLM Complex.ofRealCLM

@[simp] theorem complex_apply {a : ℝ} (ha : 0<a) (p : ℝ[X]) (x : ℝ) :
    complexSchwartz ha p x = (polyHeat a p x:ℂ) := rfl

theorem poly_poisson {a : ℝ} (ha : 0<a) (p : ℝ[X]) (u : ℝ) :
    (∑' n:ℤ, complexSchwartz ha p (u+n)) =
      ∑' n:ℤ, 𝓕 (complexSchwartz ha p) n * AddCircle.fourier n (u:UnitAddCircle) :=
  SchwartzMap.tsum_eq_tsum_fourier _ _

#print axioms realSchwartz
#print axioms poly_poisson
end AdS5CFT4.Localization.SphereYMHeat
