import AdS5CFT4.Localization.CharacteristicHeat
import AdS5CFT4.Localization.LaguerreWilson

/-! Actual doubly translated Hermite Gram entries needed for compact
sphere Wilson loops. Independent translation sources produce a*b,
not merely the square of one source. -/
noncomputable section
open MeasureTheory Polynomial Finset
namespace AdS5CFT4.Localization.SphereYMHeat
open CharacteristicHeat

def shiftGram (n m : ℕ) (a b : ℝ) : ℝ :=
  gaussianPoly (shiftedHermite n a * shiftedHermite m b) 0

theorem shiftGram_actual (n m : ℕ) (a b : ℝ) :
    shiftGram n m a b = ∫ x, (hermiteR n).eval (x+a)*(hermiteR m).eval (x+b) ∂stdGaussian := by
  simp [shiftGram,shiftedHermite,gaussianPoly,eval_comp]

theorem shiftGram_raise (n : ℕ) (q : ℝ[X]) (a : ℝ) :
    gaussianPoly (shiftedHermite (n+1) a * q) 0 =
      a * gaussianPoly (shiftedHermite n a*q) 0 +
      gaussianPoly (shiftedHermite n a*q.derivative) 0 := by
  rw [shifted_recur,sub_mul,add_mul,mul_assoc,mul_assoc,gaussianPoly_sub,gaussianPoly_add,
    gaussianPoly_stein,derivative_mul,gaussianPoly_add,gaussianPoly_C_mul]
  ring

theorem shifted_lower (m : ℕ) (b : ℝ) :
    (shiftedHermite (m+1) b).derivative = C (m+1:ℝ)*shiftedHermite m b := by
  unfold shiftedHermite
  rw [derivative_comp,hermiteR_lower,mul_comp,C_comp]
  simp

theorem shiftGram_both (n m : ℕ) (a b : ℝ) :
    shiftGram (n+1) (m+1) a b =
      a * shiftGram n (m+1) a b + (m+1:ℝ)*shiftGram n m a b := by
  unfold shiftGram
  rw [shiftGram_raise,shifted_lower,show shiftedHermite n a*(C (m+1:ℝ)*shiftedHermite m b) =
    C (m+1:ℝ)*(shiftedHermite n a*shiftedHermite m b) by ring,gaussianPoly_C_mul]

theorem shiftGram_zero_left (m : ℕ) (a b : ℝ) :
    shiftGram 0 m a b=b^m := by
  simpa [shiftGram,shiftedHermite] using shifted_average m b

theorem shiftGram_zero_right (n : ℕ) (a b : ℝ) :
    shiftGram n 0 a b=a^n := by
  simpa [shiftGram,shiftedHermite] using shifted_average n a

private theorem D_one (a : ℝ) : oscillatorD a 1 = a • (1:ℝ[X]) := by
  simp [oscillatorD,Module.algebraMap_end_apply]
private theorem D_pow_succ (a : ℝ) (m : ℕ) :
    oscillatorD a (X^(m+1)) =
      a • (X^(m+1):ℝ[X]) + ((m+1:ℕ):ℝ) • (X^m:ℝ[X]) := by
  simp [oscillatorD,Module.algebraMap_end_apply,Polynomial.smul_eq_C_mul]

theorem shiftGram_operator (n m : ℕ) (a b : ℝ) :
    shiftGram n m a b = (((oscillatorD a)^n) (X^m)).eval b := by
  induction n generalizing m with
  | zero => rw [shiftGram_zero_left]; simp
  | succ n ih =>
    cases m with
    | zero =>
      have K:=ih 0
      rw [shiftGram_zero_right] at K ⊢
      rw [pow_succ (oscillatorD a),mul_apply_eq_comp,pow_zero,D_one,map_smul,eval_smul]
      simp only [smul_eq_mul,pow_zero] at *
      rw [pow_succ]
      linear_combination a*K
    | succ m =>
      rw [shiftGram_both,ih (m+1),ih m,pow_succ (oscillatorD a),mul_apply_eq_comp,D_pow_succ,
        map_add,map_smul,map_smul,eval_add,eval_smul,eval_smul]
      simp only [smul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem shiftGram_diag_sum (n : ℕ) (a b : ℝ) :
    shiftGram n n a b =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*(n.descFactorial (n-k):ℝ)*(a*b)^k := by
  rw [shiftGram_operator,oscillatorD,
    Commute.add_pow (Algebra.commutes (A:=Module.End ℝ ℝ[X]) a Polynomial.derivative),
    LinearMap.sum_apply,eval_finsetSum]
  apply sum_congr rfl; intro k hk
  rw [mul_apply_eq_comp,natCast_apply_eq_smul,mul_apply_eq_comp,←map_pow,
    Module.algebraMap_end_apply,map_nsmul,pow_apply_eq_iterate,
    Polynomial.iterate_derivative_X_pow_eq_smul]
  simp only [eval_smul,smul_eq_mul,nsmul_eq_mul,eval_mul,eval_natCast,eval_pow,eval_X]
  rw [show n-(n-k)=k by have := mem_range_succ_iff.mp hk;omega,mul_pow]
  ring

theorem shiftGram_diag (n : ℕ) (a b : ℝ) :
    shiftGram n n a b = (n.factorial:ℝ)*(laguerre n).eval (-(a*b)) := by
  rw [shiftGram_diag_sum,laguerre_negative,Finset.mul_sum]
  apply sum_congr rfl;intro k hk
  have hk' : k≤n := mem_range_succ_iff.mp hk
  have H : (k.factorial:ℝ)*(n.descFactorial (n-k):ℝ)=n.factorial := by
    exact_mod_cast (show k.factorial * n.descFactorial (n-k) = n.factorial by
      simpa only [show n-(n-k)=k by omega] using Nat.factorial_mul_descFactorial (Nat.sub_le n k))
  field_simp [show (k.factorial:ℝ)≠0 by positivity]
  linear_combination (n.choose k:ℝ)*(a*b)^k*H

#print axioms shiftGram_actual
#print axioms shiftGram_diag
end AdS5CFT4.Localization.SphereYMHeat
