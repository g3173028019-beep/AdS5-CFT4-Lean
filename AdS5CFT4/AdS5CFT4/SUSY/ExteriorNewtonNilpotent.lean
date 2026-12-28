import AdS5CFT4.SUSY.ExteriorNewtonTrace
import Mathlib.Data.Complex.Basic
/-! Newton--Cayley-Hamilton consequence valid in any commutative
complex algebra (possibly nonreduced). -/
noncomputable section
namespace AdS5CFT4.SUSY.ExteriorNewton
open Matrix Polynomial Finset
open scoped Classical BigOperators
variable {R : Type*} [CommRing R] [Algebra ℂ R] [Nontrivial R]
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma coeff_differential (A : Matrix n n R)
  (h : ∀ k : ℕ, 0<k → trace (A^k)=0) (m : ℕ) :
  (m:R) * A.charpoly.coeff m = (Fintype.card n :R) * A.charpoly.coeff m := by
  have H := congrArg (fun p : R[X] => p.coeff m) (differential A h)
  cases m with
  | zero => simpa [coeff_X_mul_zero] using H
  | succ m => simpa [coeff_X_mul, coeff_derivative, mul_comm] using H

theorem pure_charpoly (A : Matrix n n R)
    (h : ∀ k : ℕ, 0<k → trace (A^k)=0) :
  A.charpoly = X^(Fintype.card n) := by
  apply Polynomial.ext
  intro m
  by_cases hm : m=Fintype.card n
  · subst m
    rw [coeff_X_pow_self, ← charpoly_natDegree_eq_dim A]
    exact A.charpoly_monic.coeff_natDegree
  · rw [coeff_X_pow, if_neg hm]
    have H := coeff_differential A h m
    have E : ((m:ℂ)-(Fintype.card n:ℂ)) • A.charpoly.coeff m = 0 := by
      rw [sub_smul, Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast, H, sub_self]
    exact (smul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hm))

theorem nilpotent_of_traces (A : Matrix n n R)
    (h : ∀ k : ℕ, 0<k → trace (A^k)=0) :
  A^(Fintype.card n) = 0 := by
  have H := aeval_self_charpoly A
  rw [pure_charpoly A h, map_pow, aeval_X] at H
  exact H

#print axioms pure_charpoly
#print axioms nilpotent_of_traces
end AdS5CFT4.SUSY.ExteriorNewton
