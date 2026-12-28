import AdS5CFT4.SUSY.GaussEquation
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! True complex exchanged-half-weight Gauss coefficients in Re h>0.
These are the actual ordinary hypergeometric coefficients, with their
literal recurrence and holomorphic weight dependence. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Complex Set Filter AdS5CFT4.SUSY.Blocks
open scoped Topology

def complexHalfPlane:Set ℂ:={h|0<h.re}
lemma actual_halfPlane_open:IsOpen complexHalfPlane:=
  isOpen_lt continuous_const Complex.continuous_re

def complexCoeff(h:ℂ)(n:ℕ):ℂ:=(gauss h h (2*h)).coeff n
def complexWeighted(h:ℂ)(n:ℕ):ℂ:=((n:ℂ)+1)*complexCoeff h n
def complexStep(h:ℂ)(n:ℕ):ℂ:=(h+n)^2/(((n:ℂ)+1)*(2*h+n))
def complexRatio(h:ℂ)(n:ℕ):ℂ:=((n:ℂ)+2)*(h+n)^2/(((n:ℂ)+1)^2*(2*h+n))

lemma complex_regular(h:ℂ)(H:0<h.re):Regular (2*h):=by
  intro n N
  have E:=congrArg Complex.re N
  simp [Complex.mul_re] at E
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma complex_lower_ne(h:ℂ)(H:0<h.re)(n:ℕ):2*h+(n:ℂ)≠0:=complex_regular h H n

lemma actual_complex_coeff_zero(h:ℂ):complexCoeff h 0=1:=by
  norm_num [complexCoeff,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]

lemma actual_complex_coeff_step(h:ℂ)(H:0<h.re)(n:ℕ):
    complexCoeff h (n+1)=complexStep h n*complexCoeff h n:=by
  have E:=gauss_step h h (2*h) (complex_regular h H) n
  have N:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  unfold complexCoeff complexStep
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero N (complex_lower_ne h H n))]
  linear_combination E

lemma actual_complex_weighted_one(h:ℂ)(H:0<h.re):complexWeighted h 1=h:=by
  unfold complexWeighted
  rw [actual_complex_coeff_step h H 0,actual_complex_coeff_zero]
  unfold complexStep
  have N:h≠0:=by intro E;rw [E] at H;norm_num at H
  push_cast
  field_simp [N]
  ring

lemma actual_complex_weighted_step(h:ℂ)(H:0<h.re)(n:ℕ):
    complexWeighted h (n+1)=complexRatio h n*complexWeighted h n:=by
  unfold complexWeighted complexRatio
  rw [actual_complex_coeff_step h H]
  unfold complexStep
  push_cast
  have N:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  field_simp [N,complex_lower_ne h H n]
  ring

lemma actual_complex_ratio_diff(h:ℂ)(H:0<h.re)(n:ℕ):
    complexRatio h n-1=((h^2-1)*(n:ℂ)+2*h*(h-1))/(((n:ℂ)+1)^2*(2*h+n)):=by
  unfold complexRatio
  have N:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  field_simp [N,complex_lower_ne h H n]
  ring

theorem actual_complex_coeff_holomorphic(n:ℕ):DifferentiableOn ℂ (fun h=>complexCoeff h n) complexHalfPlane:=by
  induction n with
  | zero=>simpa only [actual_complex_coeff_zero] using (differentiableOn_const (c:=(1:ℂ)) : DifferentiableOn ℂ (fun _:ℂ=>(1:ℂ)) complexHalfPlane)
  | succ n ih=>
    have P:DifferentiableOn ℂ (fun h:ℂ=>complexStep h n) complexHalfPlane:=by
      intro h hh
      have H:0<h.re:=hh
      have N:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
      have E:((n:ℂ)+1)*(2*h+n)≠0:=mul_ne_zero N (complex_lower_ne h H n)
      unfold complexStep
      exact (by fun_prop (disch:=exact E):DifferentiableAt ℂ
        (fun z:ℂ=>(z+n)^2/(((n:ℂ)+1)*(2*z+n))) h).differentiableWithinAt
    apply (P.mul ih).congr
    intro h hh
    exact actual_complex_coeff_step h hh n

#print axioms actual_complex_weighted_step
#print axioms actual_complex_ratio_diff
#print axioms actual_complex_coeff_holomorphic
end AdS5CFT4.SUSY.ComplexSpin
