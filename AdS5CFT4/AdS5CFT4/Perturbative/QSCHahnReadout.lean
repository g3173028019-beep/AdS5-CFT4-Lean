import AdS5CFT4.Perturbative.QSCHahnSymmetry
import AdS5CFT4.Perturbative.TwistThreeWilsonHarmonic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # True all-even-spin derivative and one-loop QSC spectral readout
The generic finite binomial/harmonic identity is reused from the other
lane leaf, but the physical spin and rising basis are those of L=2.
The nonzero values at both normalization points were proved from
actual polynomial uniqueness/reflection, not assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset

theorem rising_derivative(n:ℕ):(risingPoly (n+1)).derivative.eval 0=(n.factorial:ℂ):=by
  induction n with
  | zero=>simp [risingPoly]
  | succ n ih=>
    rw [risingPoly,derivative_mul]
    simp only [eval_add,eval_mul,eval_C,eval_X,rising_eval,rising_zero,zero_mul,add_zero,zero_add,ih]
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem derivative_weight(S n:ℕ)(H:n+1≤S):
    coefficient S (n+1)*(n.factorial:ℂ)=TwistThreeWilson.signedBin S (n+1)/((n:ℂ)+1):=by
  have N:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  apply (eq_div_iff N).mpr
  rw [←weighted S (n+1) H,Nat.factorial_succ]
  push_cast
  ring

theorem finite_harmonic(S:ℕ):
    (∑ n∈range S,TwistThreeWilson.signedBin S (n+1)/((n:ℂ)+1))= -2*(harmonic S:ℂ):=by
  have H:=congrArg (fun x:ℚ=>(x:ℂ)) (TwistThreeWilson.harmonic_identity S)
  unfold TwistThreeWilson.rationalSum TwistThreeWilson.rationalSummand at H
  push_cast at H
  simpa [TwistThreeWilson.signedBin] using H

theorem f_derivative_zero(S:ℕ):(fPoly S).derivative.eval 0= -2*(harmonic S:ℂ):=by
  rw [fPoly,derivative_sum,eval_finsetSum,sum_range_succ']
  simp only [derivative_C_mul,eval_mul,eval_C,rising_derivative]
  have Z:(risingPoly 0).derivative.eval 0=0:=by simp [risingPoly]
  rw [Z,mul_zero,add_zero,←finite_harmonic]
  apply sum_congr rfl
  intro k hk
  exact derivative_weight S k (Nat.succ_le_of_lt (mem_range.mp hk))

def qPrime(S:ℕ)(u:ℂ):ℂ:=(fPoly S).derivative.eval (rapidity u)*(-I)
theorem rapidity_hasDerivAt(u:ℂ):HasDerivAt rapidity (-I) u:=by
  have H:=(((hasDerivAt_id u).const_mul (-I))).const_add (1/2)
  convert H using 1 <;>first | (funext x;simp [rapidity] <;>ring) | ring
theorem q_hasDerivAt(S:ℕ)(u:ℂ):HasDerivAt (q S) (qPrime S u) u:=by
  have H:=((fPoly S).hasDerivAt (rapidity u)).comp u (rapidity_hasDerivAt u)
  change HasDerivAt (fun x=>f S (rapidity x)) ((fPoly S).derivative.eval (rapidity u)*(-I)) u
  simpa only [Function.comp_def,f_eval] using H

theorem derivative_minus(S:ℕ):qPrime S (-I/2)=2*I*(harmonic S:ℂ):=by
  rw [qPrime,rapidity_minus_half,f_derivative_zero]
  ring

theorem derivative_odd(M:ℕ)(u:ℂ):qPrime (2*M) (-u)= -qPrime (2*M) u:=by
  have H:=(q_hasDerivAt (2*M) (-u)).comp u (hasDerivAt_id u).neg
  have E:(fun x:ℂ=>q (2*M) (-x))=q (2*M):=funext (qEven M)
  have J:HasDerivAt (q (2*M)) (qPrime (2*M) (-u)*(-1)) u:=by
    simpa only [Function.comp_def,id_eq,E] using H
  linear_combination -J.unique (q_hasDerivAt (2*M) u)

theorem derivative_plus(M:ℕ):qPrime (2*M) (I/2)= -2*I*(harmonic (2*M):ℂ):=by
  have H:=derivative_odd M (I/2)
  rw [show -(I/2)= -I/2 by ring,derivative_minus] at H
  linear_combination H

theorem exact_gamma(M:ℕ)(g:ℂ):
    2*I*g^2*(qPrime (2*M) (I/2)/q (2*M) (I/2)-qPrime (2*M) (-I/2)/q (2*M) (-I/2))=
      8*g^2*(harmonic (2*M):ℂ):=by
  rw [q_plus,q_minus,sign_even,div_one,div_one,derivative_plus,derivative_minus]
  ring_nf
  rw [I_sq]
  ring


end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.q_hasDerivAt
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.exact_gamma
