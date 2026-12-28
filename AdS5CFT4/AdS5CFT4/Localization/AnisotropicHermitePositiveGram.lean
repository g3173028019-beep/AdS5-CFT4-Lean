import AdS5CFT4.Localization.AnisotropicWilsonPolynomial
import AdS5CFT4.Localization.LaguerreWilson
/-! Resolve the original anisotropic tilted Hermite Gram into common
unshifted occupations. This exact finite expansion keeps the contraction
index and positive factorial form visible, before any Cartan weight sum. -/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.AnisotropicWilson

def H(n k:ℕ)(s:ℝ):ℝ:=(n.choose k:ℝ)*s^(n-k)
def contraction(n m k:ℕ)(s:ℝ):ℝ:=H n k s*H m k s*k.factorial
theorem contraction_formula(n m:ℕ)(s:ℝ):
    hermiteGram n m s=exp (s^2/2)*∑k∈range (n+1),contraction n m k s:=by
  rw [hermiteGram_differential,oscillatorD,Commute.add_pow (Algebra.commutes (A:=Module.End ℝ ℝ[X]) s Polynomial.derivative),
    LinearMap.sum_apply,eval_finsetSum,mul_comm _ (exp (s^2/2))]
  congr 1
  rw [←sum_range_reflect]
  apply sum_congr rfl
  intro k K
  have N:k≤n:=mem_range_succ_iff.mp K
  simp only [Nat.add_sub_cancel]
  rw [mul_apply_eq_comp,natCast_apply_eq_smul,mul_apply_eq_comp,←map_pow,
    Module.algebraMap_end_apply,map_nsmul,pow_apply_eq_iterate,
    Polynomial.iterate_derivative_X_pow_eq_smul]
  simp only [eval_smul,smul_eq_mul,nsmul_eq_mul,eval_mul,eval_natCast,eval_pow,eval_X]
  rw [show n-(n-k)=k by omega,Nat.choose_symm N,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  unfold contraction H
  ring
theorem contraction_pad{n m L:ℕ}(N:n<L)(s:ℝ):
    hermiteGram n m s=exp (s^2/2)*∑k:Fin L,contraction n m k s:=by
  rw [contraction_formula,Fin.sum_univ_eq_sum_range (fun k↦contraction n m k s) L]
  congr 1
  apply sum_subset (range_mono (by omega))
  intro k K Hk
  have J:n<k:=by simp only [mem_range,not_lt] at Hk;omega
  simp [contraction,H,Nat.choose_eq_zero_of_lt J]
#print axioms contraction_formula
#print axioms contraction_pad
end AdS5CFT4.Localization.AnisotropicWilson
