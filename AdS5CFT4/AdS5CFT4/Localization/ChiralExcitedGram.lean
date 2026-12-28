import AdS5CFT4.Localization.LaguerreWilson
/-! # A Hermite particle–hole matrix element to every energy gap J
The first argument is any occupied level, the second may be outside the
Fermi sea. The polynomial is an associated Laguerre factor, proved from
the measured Gaussian, not an ansatz for the Wilson/local matrix element. -/
open Polynomial Finset Real
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ChiralExcitedGram

def transfer (n J : ℕ) (t : ℝ) := hermiteGram n (n+J) t/(n.factorial:ℝ)
def assoc (n J : ℕ) (u : ℝ) := ∑ k∈range (n+1),((n+J).choose (k+J):ℝ)*u^k/k.factorial

theorem differentiate (n J : ℕ) (t : ℝ) :
    (((oscillatorD t)^n) (X^(n+J))).eval t=
       ∑ k∈range (n+1), (n.choose k:ℝ)*((n+J).descFactorial (n-k):ℝ)*((t^2)^k*t^J) := by
  rw [oscillatorD,Commute.add_pow (Algebra.commutes (A:=Module.End ℝ ℝ[X]) t Polynomial.derivative),
    LinearMap.sum_apply,Polynomial.eval_finsetSum]
  apply sum_congr rfl;intro k hk
  have le := mem_range_succ_iff.mp hk
  rw [mul_apply_eq_comp,natCast_apply_eq_smul,mul_apply_eq_comp,←map_pow,
    Module.algebraMap_end_apply,map_nsmul,pow_apply_eq_iterate,Polynomial.iterate_derivative_X_pow_eq_smul]
  simp only [Polynomial.eval_smul,smul_eq_mul,nsmul_eq_mul,Polynomial.eval_mul,
    Polynomial.eval_natCast,Polynomial.eval_pow,eval_X]
  rw [show n+J-(n-k)=k+J by omega,pow_add,pow_right_comm]
  ring

theorem combinatorial (n J k : ℕ) (le : k≤n) :
    (n.choose k:ℝ)*((n+J).descFactorial (n-k):ℝ)/(n.factorial:ℝ)=
    ((n+J).choose (k+J):ℝ)/k.factorial := by
  have e : (n+J).choose (n-k)=(n+J).choose (k+J) := by
    rw [←Nat.choose_symm (n:=n+J) (k:=k+J) (by omega)];congr 1;omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,e,Nat.cast_mul]
  have h : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  field_simp (disch := positivity)
  linear_combination (norm:=ring_nf) (((n+J).choose (k+J):ℝ))*h

theorem exact_gram (n J : ℕ) (t : ℝ) :
    transfer n J t=exp (t^2/2)*t^J*assoc n J (t^2) := by
  rw [transfer,hermiteGram_differential,differentiate,assoc,Finset.sum_mul,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl;intro k hk
  linear_combination (norm:=ring_nf) (exp (t^2/2)*(t^2)^k*t^J)*(combinatorial n J k (mem_range_succ_iff.mp hk))

#print axioms exact_gram
end AdS5CFT4.Localization.ChiralExcitedGram
