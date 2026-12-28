import AdS5CFT4.Localization.Planar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The actual semicircle law observable
Use radius 2: ρ(y)=√(4−y²)/(2π) on [−2,2]. The source is s with
u=s²=λ/4. We compare the continuum exponential integral to the *already*
controlled finite-N Wilson limit, not to an assumed saddle. -/
open MeasureTheory Real Finset Filter
open scoped Interval Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization

def semicircle (f : ℝ → ℝ) : ℝ := (1/(2*π)) * ∫ y in (-2:ℝ)..2, √(4-y^2) * f y

theorem semicircle_angular (f : ℝ → ℝ) (hf : Continuous f) :
    semicircle f = (2/π) * ∫ θ in (0:ℝ)..π, sin θ^2 * f (-2*cos θ) := by
  let g : ℝ → ℝ := fun y ↦ √(4-y^2)*f y
  have hh := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (f := fun x ↦ -2 * cos x) (f' := fun x ↦ 2*sin x) (g := g)
    (fun θ _ ↦ by convert (Real.hasDerivAt_cos θ).const_mul (-2:ℝ) using 1; ring)
    (by fun_prop) (by dsimp [g]; fun_prop)
  simp only [cos_zero, mul_one, cos_pi, mul_neg_one, neg_neg] at hh
  have ha : (∫ x in (0:ℝ)..π, (g ∘ (fun x ↦ -2*cos x)) x * (2*sin x)) =
      4 * ∫ x in (0:ℝ)..π, sin x^2 * f (-2*cos x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : θ ∈ Set.Icc (0:ℝ) π := by simpa [Set.uIcc_of_le Real.pi_pos.le] using hθ
    have hsin := Real.sin_nonneg_of_mem_Icc hθ'
    have hroot : √(4-(-2*cos θ)^2) = 2*sin θ := by
      rw [show 4-(-2*cos θ)^2 = (2*sin θ)^2 by nlinarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq (by positivity)]
    simp only [Function.comp_apply, g, hroot]
    ring
  unfold semicircle
  change 1/(2*π) * (∫ y in (-2:ℝ)..2, g y) = _
  rw [← hh, ha]; ring

private def trigMoment (n : ℕ) : ℝ := ∫ θ in (0:ℝ)..π, cos θ^n
private theorem trig_rec (n : ℕ) :
    trigMoment (n+2) = ((n:ℝ)+1)/((n:ℝ)+2)*trigMoment n := by
  unfold trigMoment
  rw [integral_cos_pow]
  simp

private theorem trig_odd (k : ℕ) : trigMoment (2*k+1) = 0 := by
  induction k with
  | zero => simp [trigMoment]
  | succ k ih => rw [show 2*(k+1)+1=2*k+1+2 by omega, trig_rec, ih, mul_zero]

private theorem trig_even (k : ℕ) :
    trigMoment (2*k) = π * ((2*k).factorial : ℝ) /
      (4^k*(k.factorial : ℝ)^2) := by
  induction k with
  | zero => simp [trigMoment]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, trig_rec, ih,
      Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ (4:ℝ)]
    push_cast
    field_simp (disch := positivity); ring

private theorem semicircle_power (n : ℕ) :
    semicircle (fun y ↦ y^n) = (2/π)*(-2:ℝ)^n*(trigMoment n - trigMoment (n+2)) := by
  rw [semicircle_angular _ (by fun_prop)]
  have he (θ : ℝ) : sin θ^2 * (-2*cos θ)^n =
      (-2:ℝ)^n * (cos θ^n - cos θ^(n+2)) := by
    rw [Real.sin_sq, mul_pow, pow_add]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · unfold trigMoment; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- All actual even spectral moments, i.e. the Catalan numbers. -/
theorem semicircle_even_moment (k : ℕ) :
    semicircle (fun y ↦ y^(2*k)) = ((2*k).factorial:ℝ)/(k.factorial*(k+1).factorial:ℝ) := by
  rw [semicircle_power, trig_rec, trig_even, pow_mul]
  norm_num only [even_two, Even.neg_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.factorial_succ k]
  push_cast
  field_simp (disch := positivity); ring

theorem semicircle_odd_moment (k : ℕ) :
    semicircle (fun y ↦ y^(2*k+1)) = 0 := by
  rw [semicircle_power, trig_odd k, show 2*k+1+2=2*(k+1)+1 by omega, trig_odd]
  ring

@[simp] theorem semicircle_mass : semicircle (fun _ ↦ 1) = 1 := by
  simpa using semicircle_even_moment 0

#print axioms semicircle_even_moment
#print axioms semicircle_odd_moment
end AdS5CFT4.Localization
