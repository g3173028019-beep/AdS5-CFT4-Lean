import AdS5CFT4.Gauge.ROpticalHorizon
/-! Terminating Gauss family at arbitrary nonresonant c. Reuse the
previously checked generic Euler-polynomial differential operator
from the genuine D3 optical calculation; the actual Rindler c is not
the optical c=2 and is independently proved nonresonant below. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Polynomial Complex
open scoped Polynomial
open AdS5CFT4.Gauge.ROptics (euler gauss gauss_eval)
def gaussCoeff (n:ℕ)(b c:ℂ):ℕ→ℂ
  | 0=>1
  | k+1=>(((k:ℂ)-(n:ℂ))*((k:ℂ)+b)/(((k:ℂ)+1)*((k:ℂ)+c)))*gaussCoeff n b c k
theorem truncate_coeff (n:ℕ)(b c:ℂ){k:ℕ}(H:n+1≤k):gaussCoeff n b c k=0:=by
  induction k,H using Nat.le_induction with
  | base=>simp [gaussCoeff]
  | succ k h ih=>simp [gaussCoeff,ih]
def gaussPoly(n:ℕ)(b c:ℂ):ℂ[X]:=∑j∈Finset.range (n+1),monomial j (gaussCoeff n b c j)
theorem gauss_poly_coeff(n:ℕ)(b c:ℂ)(k:ℕ):(gaussPoly n b c).coeff k=gaussCoeff n b c k:=by
  unfold gaussPoly
  simp only [finsetSum_coeff,coeff_monomial_apply,Finset.sum_ite_eq,Finset.mem_range]
  split_ifs with H
  · rfl
  · exact (truncate_coeff n b c (by omega)).symm
theorem generic_euler_coeff(a:ℂ)(P:ℂ[X])(k:ℕ):(euler a P).coeff k=((k:ℂ)+a)*P.coeff k:=by
  cases k with
  | zero=>simp [euler,coeff_C_mul]
  | succ k=>simp only [euler,coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative,Nat.cast_succ];ring
theorem genuine_gauss_polynomial(n:ℕ)(b c:ℂ)(C:∀k:ℕ,(k:ℂ)+c≠0):
    gauss (-(n:ℂ)) b c (gaussPoly n b c)=0:=by
  ext k
  unfold gauss
  simp only [coeff_sub,generic_euler_coeff,coeff_derivative,gauss_poly_coeff,coeff_zero]
  rw [gaussCoeff]
  push_cast
  have K:(k:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero k
  field_simp [K,C k];ring
theorem gauss_poly_value_zero(n:ℕ)(b c:ℂ):(gaussPoly n b c).eval 0=1:=by
  rw [←coeff_zero_eq_eval_zero,gauss_poly_coeff];rfl
theorem gauss_poly_equation(n:ℕ)(b c z:ℂ)(C:∀k:ℕ,(k:ℂ)+c≠0):
    z*(1-z)*((gaussPoly n b c).derivative.derivative.eval z)+
      (c-(1-(n:ℂ)+b)*z)*((gaussPoly n b c).derivative.eval z)+(n:ℂ)*b*(gaussPoly n b c).eval z=0:=by
  have E:=congrArg (fun P:ℂ[X]=>P.eval z) (genuine_gauss_polynomial n b c C)
  rw [gauss_eval,Polynomial.eval_zero] at E
  linear_combination E
#print axioms gauss_poly_equation
#print axioms gauss_poly_value_zero
end AdS5CFT4.Gauge.Rindler
