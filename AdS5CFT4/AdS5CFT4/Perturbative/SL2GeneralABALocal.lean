import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic

/-! Literal noncompact j=1/2 one-site Lax operator in the divided-jet
polynomial realization. Its actual coefficients are evaluated, rather
than assigning a nonzero Bethe wavefunction. These are the same local
generators as the independently checked two-site SL2ABACreation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.GeneralABA
open Complex Polynomial Matrix

abbrev P:=Polynomial ℂ
def raise(f:P):P:=X^2*derivative f+X*f
def lower(f:P):P:= -derivative f
def cartan(f:P):P:= X*derivative f+C (1/2:ℂ)*f
def localLax(u:ℂ)(f:P):Matrix (Fin 2) (Fin 2) P:=
  !![C u*f+C I*cartan f,C I*lower f;
     C I*raise f,C u*f-C I*cartan f]
def localWeight(u:ℂ)(a b:Fin 2)(m n:ℕ):ℂ:=((localLax u (X^m)) a b).coeff n

theorem raise_monomial(m:ℕ):raise (X^m)=C ((m:ℂ)+1)*X^(m+1):=by
  cases m with
  | zero=>simp [raise]
  | succ m=>
    unfold raise
    rw [derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ, map_add, map_one]
    ring

theorem cartan_monomial(m:ℕ):cartan (X^m)=C ((m:ℂ)+1/2)*X^m:=by
  cases m with
  | zero=>simp [cartan]
  | succ m=>
    unfold cartan
    rw [derivative_X_pow]
    simp only [Nat.add_sub_cancel,Nat.cast_succ,map_add]
    rw [pow_succ (X:P) m]
    ring

theorem weight00(u:ℂ)(m n:ℕ):localWeight u 0 0 m n=
    if n=m then u+I*((m:ℂ)+1/2) else 0:=by
  change ((C u*X^m+C I*cartan (X^m))).coeff n=_
  rw [cartan_monomial,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
  split <;>ring

theorem weight11(u:ℂ)(m n:ℕ):localWeight u 1 1 m n=
    if n=m then u-I*((m:ℂ)+1/2) else 0:=by
  change ((C u*X^m-C I*cartan (X^m))).coeff n=_
  rw [cartan_monomial,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
  split <;>ring

theorem weight10(u:ℂ)(m n:ℕ):localWeight u 1 0 m n=
    if n=m+1 then I*((m:ℂ)+1) else 0:=by
  change (C I*raise (X^m)).coeff n=_
  rw [raise_monomial,coeff_C_mul,coeff_C_mul,coeff_X_pow]
  split <;>ring

theorem weight01(u:ℂ)(m n:ℕ):localWeight u 0 1 m n=
    if m=n+1 then -I*(m:ℂ) else 0:=by
  change (C I*lower (X^m)).coeff n=_
  cases m with
  | zero=>simp [lower]
  | succ m=>
    unfold lower
    rw [derivative_X_pow,Nat.add_sub_cancel,coeff_C_mul,coeff_neg,coeff_C_mul,coeff_X_pow]
    by_cases H:n=m
    · subst n;simp;ring
    · simp [H,Ne.symm H]

theorem weight_delta {u:ℂ}{a b:Fin 2}{m n:ℕ}(H:localWeight u a b m n≠0):
    (n:ℤ)-(m:ℤ)=(a.val:ℤ)-(b.val:ℤ):=by
  fin_cases a <;> fin_cases b
  · change localWeight u 0 0 m n≠0 at H
    rw [weight00] at H
    split at H <;>simp_all
  · change localWeight u 0 1 m n≠0 at H
    rw [weight01] at H
    split at H <;>simp_all
  · change localWeight u 1 0 m n≠0 at H
    rw [weight10] at H
    split at H <;>simp_all
  · change localWeight u 1 1 m n≠0 at H
    rw [weight11] at H
    split at H <;>simp_all

#print axioms weight00
#print axioms weight11
#print axioms weight10
#print axioms weight01
#print axioms weight_delta
end AdS5CFT4.Perturbative.SL2.GeneralABA
