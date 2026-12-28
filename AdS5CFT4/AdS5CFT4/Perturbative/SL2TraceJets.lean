import AdS5CFT4.Perturbative.SL2LightRay
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Local twist-two primaries are genuine nonzero scalar color traces

In null-line gauge A₊=0, the covariant letter D₊ᵏZ/k! is the actual polynomial
matrix jet. Pair its two-site basis with the coefficients of the translation-
invariant light-ray primary (x−y)^S. For every physical even S an explicit
traceless rank-two scalar configuration makes this cyclic operator nonzero.
No assertion is made that a gauge choice derives the quantum loop kernel.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Matrix Polynomial
open scoped Polynomial BigOperators

def weight (s j : ℕ) : ℝ := (s.choose j:ℝ)*(-1:ℝ)^(s-j)
theorem primary_coeffs (S : ℕ) (x y : ℝ) :
    primary S x y=∑ j∈range (S+1),weight S j*x^j*y^(S-j) := by
  rw [primary,sub_eq_add_neg,add_pow]
  apply sum_congr rfl;intro i _
  rw [show -y=(-1)*y by ring,mul_pow,weight];ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def jet (Z : Matrix ι ι ℝ[X]) (k : ℕ) : Matrix ι ι ℝ := fun i j=>(Z i j).coeff k
theorem divided_jet (Z : Matrix ι ι ℝ[X]) (k : ℕ) (i j : ι) :
    jet Z k i j=(derivative^[k] (Z i j)).eval 0/(k.factorial:ℝ) := by
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp [jet,Nat.descFactorial_self,nsmul_eq_mul, Nat.factorial_ne_zero]

def localTrace (Z : Matrix ι ι ℝ[X]) (s : ℕ) :=
  ∑ j∈range (s+1),weight s j*(jet Z j*jet Z (s-j)).trace

def color : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
def scalar (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ[X] := fun i j=>Polynomial.monomial m (color i j)
theorem actual_su2 (m : ℕ) : (scalar m).trace=0 := by
  simp [scalar,color,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
theorem jet_source (m j : ℕ) : jet (scalar m) j=(if j=m then color else 0) := by
  ext i k
  by_cases h : j=m <;> simp only [jet,scalar,Polynomial.coeff_monomial_apply,h,ite_true,ite_false,Matrix.zero_apply]
theorem color_trace : (color*color).trace=2 := by
  norm_num [color,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]

theorem physical_nonzero (m : ℕ) : localTrace (scalar m) (2*m)=2*weight (2*m) m ∧
    localTrace (scalar m) (2*m)≠0 := by
  have id : localTrace (scalar m) (2*m)=2*weight (2*m) m := by
    rw [localTrace,Finset.sum_eq_single m]
    · rw [show 2*m-m=m by omega,jet_source,if_pos rfl,color_trace,mul_comm]
    · intro j _ hj;simp [jet_source,hj]
    · intro h;exfalso;exact h (mem_range.mpr (by omega))
  refine ⟨id,?_⟩
  rw [id,weight]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by exact_mod_cast (Nat.choose_pos (show m≤2*m by omega)).ne')
    (pow_ne_zero _ (by norm_num)))

end AdS5CFT4.Perturbative.SL2
#print axioms AdS5CFT4.Perturbative.SL2.divided_jet
#print axioms AdS5CFT4.Perturbative.SL2.physical_nonzero
