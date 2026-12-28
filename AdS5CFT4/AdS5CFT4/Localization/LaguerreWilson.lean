import AdS5CFT4.Localization.MatrixIntegral
import AdS4CFT3.D4FluxHalfBPSRadialLaguerre

/-! # Finite-rank Wilson loop from the actual localized integral

The ordinary Laguerre polynomial is shared with the 4/3 project. Nothing about
its original oscillator/ABJM interpretation is imported into the physical argument. -/
open Polynomial Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization

private abbrev EndP := Module.End ℝ ℝ[X]
private def shiftD (t : ℝ) : EndP := algebraMap ℝ EndP t + Polynomial.derivative

private lemma shiftD_one (t : ℝ) : shiftD t 1 = t • (1 : ℝ[X]) := by
  simp [shiftD, Module.algebraMap_end_apply]

private lemma shiftD_pow_succ (t : ℝ) (m : ℕ) : shiftD t (X^(m+1)) =
    t • (X^(m+1) : ℝ[X]) + ((m+1 : ℕ) : ℝ) • (X^m : ℝ[X]) := by
  simp [shiftD, Module.algebraMap_end_apply,
    Polynomial.smul_eq_C_mul]

/-- Independent polynomial variable X: only after all derivatives are taken
is X set equal to the real source t. -/
private theorem gram_operator (n m : ℕ) (t : ℝ) :
    hermiteGram n m t = (((shiftD t)^n) (X^m)).eval t * Real.exp (t^2/2) := by
  induction n generalizing m with
  | zero => rw [hermiteGram_comm, hermiteGram_zero_right]; simp
  | succ n ih =>
    cases m with
    | zero =>
      have h := ih 0
      rw [hermiteGram_zero_right] at h ⊢
      rw [pow_succ (shiftD t), mul_apply_eq_comp, pow_zero, shiftD_one, map_smul,
        Polynomial.eval_smul]
      simp only [smul_eq_mul, pow_zero] at *
      rw [pow_succ]
      linear_combination t*h
    | succ m =>
      rw [hermiteGram_both_succ, ih (m+1), ih m, pow_succ (shiftD t),
        mul_apply_eq_comp, shiftD_pow_succ, map_add, map_smul, map_smul,
        Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul]
      simp only [smul_eq_mul]
      ring

/-- Evaluating the commuting binomial in the derivative and the scalar source. -/
private theorem diagonal_operator (n : ℕ) (t : ℝ) :
    (((shiftD t)^n) (X^n)).eval t =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (n.descFactorial (n-k) : ℝ) * (t^2)^k := by
  rw [shiftD, Commute.add_pow (Algebra.commutes (A := EndP) t Polynomial.derivative),
    LinearMap.sum_apply, Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := mem_range_succ_iff.mp hk
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, mul_apply_eq_comp,
      ← map_pow, Module.algebraMap_end_apply, map_nsmul, pow_apply_eq_iterate,
      Polynomial.iterate_derivative_X_pow_eq_smul]
  simp only [Polynomial.eval_smul, smul_eq_mul, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, eval_X]
  rw [show n-(n-k)=k by omega, pow_right_comm]
  ring

/-- Off-diagonal extension of the exact Gaussian Hermite differential readout.
The public statement has no private auxiliary operator in its interface. -/
def oscillatorD (t : ℝ) : Module.End ℝ ℝ[X] := algebraMap ℝ (Module.End ℝ ℝ[X]) t+Polynomial.derivative

theorem hermiteGram_differential (n m : ℕ) (t : ℝ) : hermiteGram n m t =
    (((oscillatorD t)^n) (X^m)).eval t*Real.exp (t^2/2) :=
  gram_operator n m t

abbrev laguerre := AdS4CFT3.D4FluxHalfBPSRadialLaguerre.poly

theorem laguerre_negative (n : ℕ) (u : ℝ) :
    (laguerre n).eval (-u) = ∑ k ∈ range (n+1), (n.choose k : ℝ) * u^k / (k.factorial : ℝ) := by
  simp only [laguerre, AdS4CFT3.D4FluxHalfBPSRadialLaguerre.poly,
    AdS4CFT3.D4FluxHalfBPSRadialLaguerre.coeff, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply sum_congr rfl; intro k _
  rw [show -u = (-1:ℝ)*u by ring, mul_pow]
  have h : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (n.choose k : ℝ)*u^k/(k.factorial : ℝ)*h

/-- The single occupied Hermite orbit contributes the ordinary Laguerre polynomial. -/
theorem orbital_laguerre (n : ℕ) (t : ℝ) :
    orbital n t = Real.exp (t^2/2) * (laguerre n).eval (-(t^2)) := by
  rw [orbital, gram_operator, diagonal_operator, laguerre_negative,
    Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl; intro k hk
  have hk' : k ≤ n := mem_range_succ_iff.mp hk
  have h : (k.factorial : ℝ) * (n.descFactorial (n-k) : ℝ) = n.factorial := by
    exact_mod_cast (show k.factorial * n.descFactorial (n-k) = n.factorial by
      simpa only [show n - (n-k) = k by omega] using Nat.factorial_mul_descFactorial (Nat.sub_le n k))
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  linear_combination (n.choose k : ℝ) * (t^2)^k * h

theorem wilson_finite_laguerre (N : ℕ) (t : ℝ) :
    wilson N t = Real.exp (t^2/2) * (∑ j : Fin N, (laguerre j).eval (-(t^2))) / N := by
  rw [wilson_orbital_trace]
  simp_rw [orbital_laguerre, ← Finset.mul_sum]

#print axioms wilson_finite_laguerre

end AdS5CFT4.Localization


