import AdS5CFT4.Localization.Hermite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! True differential unit-variance oscillator behind the real
Hermitian Gaussian matrix measure. The oscillator has potential x²/4
and level spacing one. No independent physical identification with
the interacting SYM Hilbert space is imposed. -/
open Polynomial Real
noncomputable section
namespace AdS5CFT4.Localization.HermiteOscillator
def h(n:ℕ)(x:ℝ):ℝ:=(hermiteR n).eval x
def h1(n:ℕ)(x:ℝ):ℝ:=(hermiteR n).derivative.eval x
def h2(n:ℕ)(x:ℝ):ℝ:=(hermiteR n).derivative.derivative.eval x
lemma hermite_ode_poly(n:ℕ):
    (hermiteR n).derivative.derivative-X*(hermiteR n).derivative+C (n:ℝ)*hermiteR n=0:=by
  cases n with
  | zero=>simp [hermiteR_zero]
  | succ n=>
    rw [hermiteR_lower,Polynomial.derivative_C_mul,hermiteR_raise]
    simp only [Nat.cast_succ]
    ring
lemma hermite_ode(n:ℕ)(x:ℝ):h2 n x-x*h1 n x+(n:ℝ)*h n x=0:=by
  have E:=congrArg (Polynomial.eval x) (hermite_ode_poly n)
  simpa [h,h1,h2,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul] using E
lemma hJet(n:ℕ)(x:ℝ):HasDerivAt (h n) (h1 n x) x:=(hermiteR n).hasDerivAt x
lemma h1Jet(n:ℕ)(x:ℝ):HasDerivAt (h1 n) (h2 n x) x:=(hermiteR n).derivative.hasDerivAt x
def env(x:ℝ):ℝ:=exp (-x^2/4)
def psi(n:ℕ)(x:ℝ):ℝ:=env x*h n x
def psi1(n:ℕ)(x:ℝ):ℝ:=env x*(h1 n x-x/2*h n x)
def psi2(n:ℕ)(x:ℝ):ℝ:=env x*(h2 n x-x*h1 n x+(x^2/4-1/2)*h n x)
lemma envJet(x:ℝ):HasDerivAt env (-(x/2)*env x) x:=by
  have H:=(((hasDerivAt_id' x).pow 2).neg.div_const 4).exp
  convert H using 1
  · rfl
  · unfold env
    norm_num
    ring
lemma psiJet(n:ℕ)(x:ℝ):HasDerivAt (psi n) (psi1 n x) x:=by
  convert (envJet x).fun_mul (hJet n x) using 1
  · rfl
  · unfold psi1
    ring
lemma psi1Jet(n:ℕ)(x:ℝ):HasDerivAt (psi1 n) (psi2 n x) x:=by
  have J:HasDerivAt (fun x:ℝ↦x/2) (1/2) x:=by simpa using ((hasDerivAt_id' x).div_const 2)
  have H:=(envJet x).fun_mul ((h1Jet n x).fun_sub (J.fun_mul (hJet n x)))
  convert H using 1
  · rfl
  · unfold psi2
    ring
/-- The actual second derivative and harmonic confinement satisfy the
stationary Schrödinger equation, including the zero-point energy. -/
theorem one_body(n:ℕ)(x:ℝ):
    -deriv (deriv (psi n)) x+(x^2/4)*psi n x=((n:ℝ)+1/2)*psi n x:=by
  have E:deriv (psi n)=psi1 n:=funext fun t↦(psiJet n t).deriv
  rw [E,(psi1Jet n x).deriv]
  unfold psi psi2
  linear_combination -env x*hermite_ode n x
#print axioms one_body
end AdS5CFT4.Localization.HermiteOscillator
