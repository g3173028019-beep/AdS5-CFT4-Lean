import AdS5CFT4.Perturbative.QSCHahnJacobiReal
import AdS5CFT4.Perturbative.QSCHahnReadout
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Reality and simplicity of every actual finite-spin QSC root
Use the positive Jacobi recursion, not a physical real-root assumption.
The imaginary Wronskian is Im(u) times a strictly positive mass.
The derivative Wronskian on the real line is strictly positive by a
parallel recurrence, excluding repeated roots. Transfer both facts
through the proved nonzero normalization to the actual Q polynomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

def jacCurrent(n:ℕ)(z:ℂ):ℝ:=(jacValue n z).re*(jacValue (n+1) z).im-
    (jacValue n z).im*(jacValue (n+1) z).re
def jacMass:ℕ→ℂ→ℝ
  | 0,_=>1
  | n+1,z=>normSq (jacValue (n+1) z)+jacBeta n*jacMass n z

theorem jacMass_pos(n:ℕ)(z:ℂ):0<jacMass n z:=by
  induction n with
  | zero=>norm_num [jacMass]
  | succ n ih=>
    exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (mul_pos (jacBeta_pos n) ih)

theorem jacCurrent_next(n:ℕ)(z:ℂ):
    jacCurrent (n+1) z=z.im*normSq (jacValue (n+1) z)+jacBeta n*jacCurrent n z:=by
  unfold jacCurrent
  rw [jacValue_rec]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,normSq_apply]
  ring

theorem jacCurrent_mass(n:ℕ)(z:ℂ):jacCurrent n z=z.im*jacMass n z:=by
  induction n with
  | zero=>simp [jacCurrent,jacValue_zero,jacValue_one,jacMass]
  | succ n ih=>
    rw [jacCurrent_next,ih,jacMass]
    ring

theorem jac_root_real {n:ℕ}{z:ℂ}(H:jacValue n z=0):z.im=0:=by
  cases n with
  | zero=>rw [jacValue_zero] at H;norm_num at H
  | succ n=>
    have E:=jacCurrent_mass n z
    unfold jacCurrent at E
    rw [H] at E
    simp only [zero_re,zero_im,mul_zero,sub_self] at E
    exact (mul_eq_zero.mp E.symm).resolve_right (jacMass_pos n z).ne'

theorem q_root_real {n:ℕ}{z:ℂ}(H:q n z=0):z.im=0:=by
  rw [q_jacobi] at H
  exact jac_root_real ((mul_eq_zero.mp H).resolve_left (jacScale_ne n))

def rValue(n:ℕ)(x:ℝ):ℝ:=(realHahn n).eval x
def rDer(n:ℕ)(x:ℝ):ℝ:=(realHahn n).derivative.eval x

theorem rValue_rec(n:ℕ)(x:ℝ):rValue (n+2) x=x*rValue (n+1) x-jacBeta n*rValue n x:=by
  simp [rValue,realHahn]
theorem rDer_rec(n:ℕ)(x:ℝ):rDer (n+2) x=rValue (n+1) x+x*rDer (n+1) x-jacBeta n*rDer n x:=by
  simp [rDer,rValue,realHahn,derivative_mul]
  <;>ring

def jacWronskian(n:ℕ)(x:ℝ):ℝ:=rDer (n+1) x*rValue n x-rValue (n+1) x*rDer n x

theorem jacWronskian_next(n:ℕ)(x:ℝ):
    jacWronskian (n+1) x=(rValue (n+1) x)^2+jacBeta n*jacWronskian n x:=by
  unfold jacWronskian
  rw [rValue_rec,rDer_rec]
  ring

theorem jacWronskian_pos(n:ℕ)(x:ℝ):0<jacWronskian n x:=by
  induction n with
  | zero=>norm_num [jacWronskian,rDer,rValue,realHahn]
  | succ n ih=>
    rw [jacWronskian_next]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (jacBeta_pos n) ih)

theorem jac_realRoot_derivative {n:ℕ}{x:ℝ}(H:rValue n x=0):rDer n x≠0:=by
  cases n with
  | zero=>simp [rValue,realHahn] at H
  | succ n=>
    intro E
    have P:=jacWronskian_pos n x
    unfold jacWronskian at P
    rw [H,E,zero_mul,zero_mul,sub_zero] at P
    exact (lt_irrefl _) P

theorem jacValue_real(n:ℕ)(x:ℝ):jacValue n (x:ℂ)=(rValue n x:ℂ):=by
  unfold jacValue rValue
  rw [aeval_def]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

def jacPolyC(n:ℕ):Polynomial ℂ:=(realHahn n).map (algebraMap ℝ ℂ)
theorem jacPolyC_eval(n:ℕ)(z:ℂ):(jacPolyC n).eval z=jacValue n z:=by
  unfold jacPolyC jacValue
  apply eval_map_algebraMap

theorem jacPolyC_der_real(n:ℕ)(x:ℝ):(jacPolyC n).derivative.eval (x:ℂ)=(rDer n x:ℂ):=by
  unfold jacPolyC rDer
  rw [derivative_map,eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

theorem q_root_simple {n:ℕ}{z:ℂ}(H:q n z=0):qPrime n z≠0:=by
  have R:q n z=jacScale n*jacValue n z:=q_jacobi n z
  have J:jacValue n z=0:=(mul_eq_zero.mp (R ▸ H)).resolve_left (jacScale_ne n)
  have E:z=(z.re:ℂ):=by
    apply Complex.ext
    · simp
    · simp [q_root_real H]
  rw [E,jacValue_real] at J
  have V:rValue n z.re=0:=by exact_mod_cast J
  have L:rDer n z.re≠0:=jac_realRoot_derivative V
  have F:q n=(fun u:ℂ=>jacScale n*(jacPolyC n).eval u):=by
    funext u;rw [jacPolyC_eval,q_jacobi]
  have A:HasDerivAt (q n) (jacScale n*(jacPolyC n).derivative.eval z) z:=by
    rw [F]
    exact ((jacPolyC n).hasDerivAt z).const_mul (jacScale n)
  rw [(q_hasDerivAt n z).unique A]
  apply mul_ne_zero (jacScale_ne n)
  rw [E,jacPolyC_der_real]
  exact_mod_cast L

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.q_root_real
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.q_root_simple
