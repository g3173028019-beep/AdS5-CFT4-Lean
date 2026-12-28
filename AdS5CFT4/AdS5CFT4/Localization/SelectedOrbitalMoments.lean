import AdS5CFT4.Localization.LaguerreWilson
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! All-degree actual one-orbital moments, with monotonicity in
the occupied Hermite level. The variance-one Gaussian moment and
exact finite Laguerre MGF give a truncated positive coefficient
formula; no guessed large-level expansion or odd-moment fitting. -/
open Polynomial MeasureTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
lemma gaussianPoly_d(p:ℝ[X])(t:ℝ):HasDerivAt (gaussianPoly p) (gaussianPoly (X*p) t) t:=by
  induction p using Polynomial.induction_on' with
  | add p q P Q=>
    rw [mul_add,gaussianPoly_add]
    rw [show gaussianPoly (p+q)=gaussianPoly p+gaussianPoly q from funext (gaussianPoly_add p q)]
    exact P.add Q
  | monomial n c=>
    have E:X*monomial n c=monomial (n+1) c:=by
      rw [←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial,pow_succ];ring
    rw [E,gaussianPoly_monomial]
    rw [show gaussianPoly (monomial n c)=fun u↦c*tiltedMoment n u from funext (gaussianPoly_monomial n c)]
    exact (tiltedMoment_hasDerivAt n t).const_mul c
lemma gaussianPoly_iter(p:ℝ[X])(d:ℕ):
    iteratedDeriv d (gaussianPoly p)=gaussianPoly (X^d*p):=by
  induction d with
  | zero=>simp
  | succ d IH=>
    rw [iteratedDeriv_succ,IH,pow_succ',mul_assoc]
    funext t
    exact (gaussianPoly_d (X^d*p) t).deriv
def orbitalMoment(n d:ℕ):ℝ:=∫x:ℝ,x^d*(hermiteR n).eval x*(hermiteR n).eval x/(n.factorial:ℝ) ∂stdGaussian
lemma orbital_moment_derivative(n d:ℕ):orbitalMoment n d=iteratedDeriv d (orbital n) 0:=by
  have E:orbital n=(fun t:ℝ↦gaussianPoly (hermiteR n*hermiteR n) t/(n.factorial:ℝ)):=rfl
  rw [E,show (fun t:ℝ↦gaussianPoly (hermiteR n*hermiteR n) t/(n.factorial:ℝ))=
      (fun t:ℝ↦gaussianPoly (hermiteR n*hermiteR n) t*(n.factorial:ℝ)⁻¹) by simp [div_eq_mul_inv],
      iteratedDeriv_mul_const_field,gaussianPoly_iter]
  unfold orbitalMoment gaussianPoly
  simp only [eval_mul,eval_pow,eval_X,zero_mul,exp_zero,mul_one,div_eq_mul_inv,integral_mul_const]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by ring)
lemma monomial_derivative(d m:ℕ):
    iteratedDeriv d (fun t:ℝ↦t^m*exp (t^2/2)) 0=
      ((d.choose m:ℝ)*m.factorial)*tiltedMoment (d-m) 0:=by
  rw [iteratedDeriv_fun_mul (f:=fun t:ℝ↦t^m) (g:=fun t↦exp (t^2/2)) (by fun_prop) (by fun_prop)]
  simp_rw [iteratedDeriv_fun_pow_zero,←tiltedMoment_eq_deriv]
  by_cases H:m≤d
  · rw [sum_eq_single m]
    · simp
    · intro i _ I;simp [I]
    · simp [Nat.not_lt.mpr H]
  · rw [sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (by omega:d<m)]
    · intro i I
      have U:=mem_range_succ_iff.mp I
      simp [show i≠m by omega]
def momentCoeff(d j:ℕ):ℝ:=(d.choose (2*j):ℝ)*(2*j).factorial*tiltedMoment (d-2*j) 0/(j.factorial:ℝ)
lemma tilted_nonneg(d:ℕ):0≤tiltedMoment d 0:=by
  induction d using Nat.twoStepInduction with
  | zero=>simp
  | one=>simp [tiltedMoment_one]
  | more n A B=>
    rw [tiltedMoment_recurrence,zero_mul,zero_add]
    positivity
lemma momentCoeff_nonneg(d j:ℕ):0≤momentCoeff d j:=by
  unfold momentCoeff
  have H:=tilted_nonneg (d-2*j)
  positivity
theorem orbital_moment_formula(n d:ℕ):
    orbitalMoment n d=∑j∈range (d/2+1),(n.choose j:ℝ)*momentCoeff d j:=by
  rw [orbital_moment_derivative]
  have E:orbital n=(fun t↦∑j∈range (n+1),((n.choose j:ℝ)/j.factorial)*(t^(2*j)*exp (t^2/2))):=by
    funext t
    rw [orbital_laguerre,laguerre_negative,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_mul]
    ring
  rw [E,iteratedDeriv_fun_sum (fun _ _↦by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field,monomial_derivative]
  have A(j:ℕ):(n.choose j:ℝ)/j.factorial*((d.choose (2*j):ℝ)*(2*j).factorial*tiltedMoment (d-2*j) 0)=
      (n.choose j:ℝ)*momentCoeff d j:=by unfold momentCoeff;ring
  simp_rw [A]
  by_cases H:n+1≤d/2+1
  · apply sum_subset (range_mono H)
    intro j _ J
    have T:n<j:=by have:=not_lt.mp (mt mem_range.mpr J);omega
    simp [Nat.choose_eq_zero_of_lt T]
  · symm
    apply sum_subset (range_mono (by omega))
    intro j _ J
    have T:d<2*j:=by have:=not_lt.mp (mt mem_range.mpr J);omega
    simp [momentCoeff,Nat.choose_eq_zero_of_lt T]
theorem orbital_moment_monotone(d:ℕ):Monotone (fun n:ℕ↦orbitalMoment n d):=by
  intro a b H
  change orbitalMoment a d≤orbitalMoment b d
  rw [orbital_moment_formula,orbital_moment_formula]
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j H) (momentCoeff_nonneg d j)
theorem orbital_moment_nonneg(n d:ℕ):0≤orbitalMoment n d:=by
  rw [orbital_moment_formula]
  exact sum_nonneg (fun j _↦mul_nonneg (by positivity) (momentCoeff_nonneg d j))
#print axioms orbital_moment_formula
#print axioms orbital_moment_monotone
end AdS5CFT4.Localization.SelectedJoint
