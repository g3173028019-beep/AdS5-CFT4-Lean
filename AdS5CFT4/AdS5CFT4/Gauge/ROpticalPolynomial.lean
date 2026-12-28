import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Terminating Gauss radial polynomials for the neutral D3 Maxwell field
For a=-m, the actual radial hypergeometric equation has a polynomial
solution of degree at most m; coefficients start at one at the physical
AdS boundary. We use an exact all-m recurrence, not finitely many modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics
open Polynomial Complex
open scoped Polynomial

def coeff (m:ℕ) (b:ℂ):ℕ→ℂ
  | 0 => 1
  | j+1 => (((j:ℂ)-(m:ℂ))*((j:ℂ)+b)/(((j:ℂ)+1)*((j:ℂ)+2)))*coeff m b j
theorem truncation (m:ℕ) (b:ℂ) {k:ℕ} (h:m+1≤k):coeff m b k=0:=by
  induction k,h using Nat.le_induction with
  | base=>simp [coeff]
  | succ j h ih=>simp [coeff,ih]
def polynomial (m:ℕ) (b:ℂ):ℂ[X]:=∑j∈Finset.range (m+1),monomial j (coeff m b j)
theorem poly_coeff (m:ℕ) (b:ℂ) (k:ℕ):(polynomial m b).coeff k=coeff m b k:=by
  unfold polynomial;simp only [finsetSum_coeff,coeff_monomial_apply,Finset.sum_ite_eq,Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (truncation m b (by omega)).symm

def euler (a:ℂ) (P:ℂ[X]):ℂ[X]:=X*P.derivative+C a*P
private theorem euler_coeff (a:ℂ) (P:ℂ[X]) (k:ℕ):(euler a P).coeff k=((k:ℂ)+a)*P.coeff k:=by
  cases k with
  | zero=>simp [euler,coeff_C_mul]
  | succ k=>simp only [euler,coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative,Nat.cast_succ];ring

theorem hypergeom_identity (m:ℕ) (b:ℂ): euler 2 (polynomial m b).derivative=euler (-(m:ℂ)) (euler b (polynomial m b)):=by
  ext k
  simp only [euler_coeff,coeff_derivative]
  rw [poly_coeff,poly_coeff];rw [coeff]
  push_cast
  have x:(k:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  have y:(k:ℂ)+2≠0:=by exact_mod_cast (show k+2≠0 by omega)
  field_simp [x,y];ring

theorem gauss_equation (m:ℕ) (b z:ℂ):
    z*(1-z)*((polynomial m b).derivative.derivative.eval z)+
      (2-(1-(m:ℂ)+b)*z)*((polynomial m b).derivative.eval z)+(m:ℂ)*b*(polynomial m b).eval z=0:=by
  have e:=congrArg (fun P:ℂ[X]=>P.eval z) (hypergeom_identity m b)
  simp [euler,derivative_mul,derivative_add] at e
  linear_combination e

theorem boundary_polynomial (m:ℕ) (b:ℂ):(polynomial m b).eval 0=1:=by
  rw [←coeff_zero_eq_eval_zero,poly_coeff];rfl
#print axioms gauss_equation
end AdS5CFT4.Gauge.ROptics
