import AdS5CFT4.Perturbative.TwistThreeWilsonCoefficients
import AdS5CFT4.Perturbative.TwistThreeWilsonHarmonic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # All-even-spin one-loop Baxter energy from genuine derivatives.
Use the physical logarithmic-derivative energy readout of arXiv:0704.3586
Eq.(5.7), in units λ/(8π²). The log denominators are nonzero and the 
finite derivative sum is evaluated by the independent binomial identity.
This is the selected even q3=0 Baxter branch: it does not prove general
Bethe completeness or higher-loop anomalous dimensions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Complex Finset Polynomial
set_option linter.unusedSimpArgs false

theorem term_deriv (n : ℕ) :
    (basisPoly (n+1)).derivative.eval (I/2)=I*(n.factorial:ℂ)*((n+1).factorial:ℂ) := by
  induction n with
  | zero=>simp [basisPoly,Polynomial.derivative_pow,Complex.I_sq] <;> ring
  | succ n ih =>
      rw [basisPoly,derivative_mul]
      simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,basis_eval,at_half,
        zero_mul,add_zero,ih]
      have E : (I/2)^2+(((n+1:ℕ):ℂ)+1/2)^2=((n:ℂ)+1)*((n:ℂ)+2):=by
        push_cast
        ring_nf;rw [Complex.I_sq];ring
      rw [E]
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      ring

theorem signed_harmonic (M : ℕ) :
    (∑ n∈range M,signedBin M (n+1)/((n:ℂ)+1))= -2*(harmonic M:ℂ) := by
  have H:=congrArg (fun x:ℚ=>(x:ℂ)) (harmonic_identity M)
  unfold rationalSum rationalSummand at H
  push_cast at H
  simpa [signedBin] using H

theorem derivative_half (M:ℕ) : (Qpoly M).derivative.eval (I/2)= -2*I*(harmonic M:ℂ) := by
  rw [Qpoly,derivative_sum,eval_finsetSum,sum_range_succ']
  simp only [derivative_C_mul,eval_mul,eval_C,term_deriv]
  have Z : (basisPoly 0).derivative.eval (I/2)=0 := by simp [basisPoly]
  rw [Z,mul_zero,add_zero]
  calc
    _=I*(∑ n∈range M,signedBin M (n+1)/((n:ℂ)+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      rw [←derivative_weight M n (by simpa using mem_range.mp hn)]
      ring
    _=_ := by rw [signed_harmonic];ring

theorem eval_even (M : ℕ) (u:ℂ) : (Qpoly M).eval (-u)=(Qpoly M).eval u := by rw [Q_eval,Q_eval,Q_even]

theorem derivative_odd (M : ℕ) (u:ℂ) : (Qpoly M).derivative.eval (-u)= -(Qpoly M).derivative.eval u := by
  have H:=((Qpoly M).hasDerivAt (-u)).comp u (hasDerivAt_id u).neg
  have E : (fun x:ℂ=>(Qpoly M).eval (-x))=(fun x=>(Qpoly M).eval x):=funext (eval_even M)
  have H' : HasDerivAt (fun x:ℂ=>(Qpoly M).eval x) ((Qpoly M).derivative.eval (-u)*(-1)) u := by
    simpa only [Function.comp_def,id_eq,E] using H
  have J:=H'.unique ((Qpoly M).hasDerivAt u)
  linear_combination -J

/-- Literal Baxter energy/log-derivative difference in a nonsingular local
chart. For q3=0 and S=2M, the physical one-loop anomalous coefficient is 4H_M. -/
theorem exact_energy (M:ℕ) :
    I*((Qpoly M).derivative.eval (I/2)/(Qpoly M).eval (I/2)-
     (Qpoly M).derivative.eval (-I/2)/(Qpoly M).eval (-I/2))=4*(harmonic M:ℂ) := by
  rw [show -I/2= -(I/2) by ring,derivative_odd,derivative_half,Q_eval,Q_eval,Q_half,Q_even,Q_half]
  simp only [div_one]
  ring_nf
  simp [Complex.I_sq]

theorem spin_six_check :
    I*((Qpoly 3).derivative.eval (I/2)/(Qpoly 3).eval (I/2)-
      (Qpoly 3).derivative.eval (-I/2)/(Qpoly 3).eval (-I/2))=22/3 := by
  rw [exact_energy]
  norm_num [harmonic_succ,harmonic]

end AdS5CFT4.Perturbative.TwistThreeWilson
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.exact_energy
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.spin_six_check
