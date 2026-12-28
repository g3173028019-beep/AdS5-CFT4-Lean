import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Thermal center wall: the actual AP/periodic relative winding sum.
The zero winding is identically omitted by the division-by-zero convention. -/
namespace AdS5CFT4.Gauge.CenterWall
open Real Set
noncomputable section

def C (q : ℝ) (n : ℕ) : ℝ := 1/(n:ℝ)^4 * cos (2*π*n*q)

def P (q : ℝ) : ℝ := q^2*(3/2-2*q)

def winding (q : ℝ) (n : ℕ) : ℝ :=
  (1-(-1:ℝ)^n)*(1-cos (2*π*n*q))/(n:ℝ)^4

theorem bernoulli_eval_four (q : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 4)).eval q =
      q^4-2*q^3+q^2-1/30 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ]
  norm_num [bernoulli_four, bernoulli_three, bernoulli_two, bernoulli_one, bernoulli_zero]
  rw [show Nat.choose 4 2 = 6 by decide]
  norm_num
  ring

theorem cosine_sum {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    HasSum (C q) (-π^4/3*(q^4-2*q^3+q^2-1/30)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=2) (by decide) hq
  rw [bernoulli_eval_four] at h
  convert h using 1
  · ext n
    rfl
  · norm_num [Nat.factorial] <;> ring_nf <;> simp

theorem half_shift (q : ℝ) (n : ℕ) :
    cos (2*π*n*(q+1/2)) = (-1:ℝ)^n*cos (2*π*n*q) := by
  rw [show 2*π*n*(q+1/2) = 2*π*n*q + n*π by ring,
      cos_add, cos_nat_mul_pi, sin_nat_mul_pi]
  ring

theorem wind_nonneg (q : ℝ) (n : ℕ) : 0 ≤ winding q n := by
  unfold winding
  apply div_nonneg (mul_nonneg _ (sub_nonneg.mpr (cos_le_one _))) (by positivity)
  exact sub_nonneg.mpr (by
    calc (-1:ℝ)^n ≤ |(-1:ℝ)^n| := le_abs_self _
         _ = 1 := by simp)

theorem half_kernel (q : ℝ) (n : ℕ) :
    winding q n = C 0 n - C (1/2) n - C q n + C (q+1/2) n := by
  unfold winding C
  rw [half_shift]
  rw [show 2*π*n*(1/2)=n*π by ring,cos_nat_mul_pi]
  simp only [mul_zero,cos_zero]
  ring

theorem half_sum {q : ℝ} (hq : q ∈ Icc (0:ℝ) (1/2)) :
    HasSum (winding q) (π^4/3*P q) := by
  have a := cosine_sum (q:=0) (by constructor <;> norm_num)
  have b := cosine_sum (q:=1/2) (by constructor <;> norm_num)
  have c := cosine_sum (q:=q) ⟨hq.1, by linarith [hq.2]⟩
  have d := cosine_sum (q:=q+1/2) ⟨by linarith [hq.1], by linarith [hq.2]⟩
  convert ((a.sub b).sub c).add d using 1
  · ext n
    exact half_kernel q n
  · unfold P
    ring

theorem reflect (q : ℝ) : winding (1-q) = winding q := by
  ext n
  unfold winding
  rw [show 2*π*n*(1-q)=-(2*π*n*q)+n*(2*π) by ring,
      cos_add_nat_mul_two_pi, cos_neg]

def profile (q : ℝ) : ℝ := if q ≤ 1/2 then P q else P (1-q)

theorem physical_sum {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    HasSum (winding q) (π^4/3*profile q) := by
  by_cases h : q ≤ 1/2
  · rw [profile, if_pos h]
    exact half_sum ⟨hq.1,h⟩
  · rw [profile, if_neg h, ←reflect q]
    exact half_sum ⟨by linarith [hq.2], by linarith⟩

#print axioms physical_sum
#print axioms wind_nonneg
end
end AdS5CFT4.Gauge.CenterWall
