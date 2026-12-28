import AdS5CFT4.Moduli.RGGPPZFlow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! Actual finite terminating hypergeometric polynomials for the
GPPZ tensor equation, normalized at the singular IR boundary.
All coefficients are fixed by recurrence; the differential equation
is proved coefficientwise for arbitrary mode number.
Cf. Bianchi–DeWolfe–Freedman–Pilch hep-th/0009156 sec.4; the
massless scalar here is an auxiliary TT equation, not a physical
massless scalar species. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
open Real Polynomial Finset
open scoped BigOperators
def c(n:ℕ):ℕ→ℝ
  | 0 =>1
  | k+1 =>((k:ℝ)-(n:ℝ))*((k:ℝ)+(n:ℝ)+4)/(((k:ℝ)+1)*((k:ℝ)+2))*c n k
theorem c_zero_out {n k:ℕ}(h:n<k):c n k=0:=by
  induction k with
  |zero=>omega
  |succ k ih=>
    unfold c
    by_cases e:n=k
    · subst n;simp
    · rw [ih (by omega)];ring
theorem recurrence(n k:ℕ):
    ((k:ℝ)+1)*((k:ℝ)+2)*c n (k+1)+((n:ℝ)*((n:ℝ)+4)-(k:ℝ)*((k:ℝ)+4))*c n k=0:=by
  rw [c]
  field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity] <;>ring
def p(n:ℕ):Polynomial ℝ:=∑k∈range (n+1),Polynomial.C (c n k)*X^k
theorem p_coeff(n k:ℕ):(p n).coeff k=c n k:=by
  unfold p;rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq];split_ifs with h
  · rfl
  · symm;exact c_zero_out (by simpa using h)
theorem p_eval0(n:ℕ):(p n).eval 0=1:=by rw [←coeff_zero_eq_eval_zero,p_coeff];rfl
theorem c_nonzero {n k:ℕ}(h:k≤n):c n k≠0:=by
  induction k with
  |zero=>simp [c]
  |succ k ih=>
    rw [c]
    have e:k<n:=by omega
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast e.ne)) (by positivity))
      (by positivity)) (ih (by omega))
theorem ode_poly(n:ℕ):
    X*(p n).derivative.derivative-X^2*(p n).derivative.derivative+
      Polynomial.C 2*(p n).derivative-Polynomial.C 5*X*(p n).derivative+
      Polynomial.C ((n:ℝ)*((n:ℝ)+4))*(p n)=0:=by
  rw [pow_two,mul_assoc X X,mul_assoc (Polynomial.C 5) X]
  ext k
  cases k with
  | zero =>
    simp only [coeff_add,coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff_derivative,p_coeff,coeff_zero]
    have e:=recurrence n 0
    norm_num at e ⊢
    linear_combination e
  | succ k =>
    cases k with
    | zero =>
      simp only [coeff_add,coeff_sub,coeff_X_mul,coeff_X_mul_zero,coeff_C_mul,coeff_derivative,p_coeff,coeff_zero]
      have e:=recurrence n 1
      norm_num at e ⊢
      linear_combination e
    | succ k =>
      simp only [coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_derivative,p_coeff,coeff_zero,Nat.cast_add,Nat.cast_one]
      have e:=recurrence n (k+1+1)
      norm_num [Nat.cast_add] at e
      linear_combination e
theorem actual_poly_equation(n:ℕ)(v:ℝ):
    v*(1-v)*(p n).derivative.derivative.eval v+(2-5*v)*(p n).derivative.eval v+
      (n:ℝ)*((n:ℝ)+4)*(p n).eval v=0:=by
  have h:=congrArg (fun f:Polynomial ℝ=>f.eval v) (ode_poly n)
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_zero] at h
  linear_combination h
def mode(n:ℕ)(v:ℝ):ℝ:=(1-v)^2*(p n).eval v
def mode1(n:ℕ)(v:ℝ):ℝ:= -2*(1-v)*(p n).eval v+(1-v)^2*(p n).derivative.eval v
def mode2(n:ℕ)(v:ℝ):ℝ:=2*(p n).eval v-4*(1-v)*(p n).derivative.eval v+
    (1-v)^2*(p n).derivative.derivative.eval v
theorem mode_jet(n:ℕ)(v:ℝ):HasDerivAt (mode n) (mode1 n v) v:=by
  apply ((((hasDerivAt_id v).const_sub 1).pow 2).fun_mul ((p n).hasDerivAt v)).congr_deriv
  unfold mode1;simp only [id_eq,Pi.pow_apply];ring
theorem mode1_jet(n:ℕ)(v:ℝ):HasDerivAt (mode1 n) (mode2 n v) v:=by
  apply (((((hasDerivAt_id v).const_sub 1).const_mul (-2)).fun_mul ((p n).hasDerivAt v)).add
    ((((hasDerivAt_id v).const_sub 1).pow 2).fun_mul ((p n).derivative.hasDerivAt v))).congr_deriv
  unfold mode2;simp only [id_eq,Pi.pow_apply];ring
theorem genuine_mode_eq(n:ℕ)(v:ℝ):
    v*(1-v)*mode2 n v+(2-v)*mode1 n v+((n:ℝ)+2)^2*mode n v=0:=by
  unfold mode2 mode1 mode
  linear_combination (1-v)^2*actual_poly_equation n v
theorem no_IR_trivial(n:ℕ):mode n 0=1:=by simp [mode,p_eval0]
#print axioms p_coeff
#print axioms ode_poly
#print axioms genuine_mode_eq
end AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
