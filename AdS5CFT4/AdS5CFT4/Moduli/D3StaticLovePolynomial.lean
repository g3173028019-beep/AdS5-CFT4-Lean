import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas
/-! Horizon-normalized shifted Legendre polynomial on x=r⁴/B−1.
The recurrence is derived at the coefficient level and verified
as an exact polynomial differential equation at every n.
All coefficients through degree n are strictly positive. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Polynomial Finset

def a (n:ℕ):ℕ→ℝ
  | 0=>1
  | j+1=>a n j*((n:ℝ)-j)*((n:ℝ)+j+1)/((j:ℝ)+1)^2

theorem a_rec(n j:ℕ):
    a n (j+1)*((j:ℝ)+1)^2=a n j*((n:ℝ)-j)*((n:ℝ)+j+1):=by
  rw [a]
  field_simp

theorem a_above(n j:ℕ)(h:n<j):a n j=0:=by
  induction j with
  | zero=>omega
  | succ k ih=>
    rw [a]
    by_cases e:n=k
    · subst k; simp
    · rw [ih (by omega)];simp

theorem a_positive(n j:ℕ)(h:j≤n):0<a n j:=by
  induction j with
  | zero=>simp [a]
  | succ k ih=>
    rw [a]
    have p:=ih (by omega)
    have s:0<(n:ℝ)-k:=sub_pos.mpr (by exact_mod_cast (show k<n by omega))
    positivity

def poly(n:ℕ):ℝ[X]:=∑ j ∈ range (n+1),C (a n j)*X^j

@[simp] theorem polyCoeff(n j:ℕ):(poly n).coeff j=a n j:=by
  rw [poly,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hj:j≤n
  · rw [sum_eq_single j]
    · simp
    · intro k hk h; simp [Ne.symm h]
    · intro h;exact (h (mem_range.mpr (by omega))).elim
  · have H(j':ℕ)(hj':j'∈range (n+1)):
        (if j=j' then a n j' else 0)=0:=by
      rw [if_neg]
      intro e;subst j';simp [mem_range] at hj';omega
    rw [Finset.sum_eq_zero H,a_above n j (by omega)]

theorem poly_zero(n:ℕ):(poly n).eval 0=1:=by simp [←coeff_zero_eq_eval_zero,a]
theorem poly_natDegree(n:ℕ):(poly n).natDegree=n:=by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; rw [polyCoeff,a_above n k hk]
  · exact le_natDegree_of_ne_zero (by rw [polyCoeff];exact (a_positive n n le_rfl).ne')

def legendreResidual(n:ℕ)(P:ℝ[X]):ℝ[X]:=
    X*(X*P.derivative.derivative)+X*P.derivative.derivative+
      C 2*(X*P.derivative)+P.derivative-C ((n:ℝ)*(n+1))*P

theorem exact_polynomial_equation(n:ℕ):legendreResidual n (poly n)=0:=by
  ext k
  have E:=a_rec n k
  rcases k with _|_|k
  · simp [legendreResidual,coeff_derivative, a]
  · simp only [legendreResidual,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,coeff_derivative,polyCoeff,coeff_zero]
    norm_num at E ⊢
    linear_combination E
  · simp only [legendreResidual,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,coeff_derivative,polyCoeff,coeff_zero]
    push_cast at E ⊢
    linear_combination E

theorem evaluated_equation(n:ℕ)(x:ℝ):
    x*(x+1)*(poly n).derivative.derivative.eval x+(2*x+1)*(poly n).derivative.eval x-
      (n:ℝ)*(n+1)*(poly n).eval x=0:=by
  have h:=congrArg (fun P:ℝ[X]=>P.eval x) (exact_polynomial_equation n)
  simp only [legendreResidual,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_zero] at h
  linear_combination h

theorem true_poly_positive(n:ℕ){x:ℝ}(xp:0≤x):0<(poly n).eval x:=by
  unfold poly
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  apply lt_of_lt_of_le (show (0:ℝ)<a n 0*x^0 by simp [a])
  have h0:0∈range (n+1):=mem_range.mpr (by omega)
  exact single_le_sum (fun (j:ℕ) (hj:j∈range (n+1))=>mul_nonneg
    (a_positive n j (by rw [mem_range] at hj;omega)).le (pow_nonneg xp _)) h0

#print axioms poly_natDegree
#print axioms exact_polynomial_equation
#print axioms evaluated_equation
#print axioms true_poly_positive
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
