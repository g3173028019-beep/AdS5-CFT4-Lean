import AdS5CFT4.Gauge.ROpticalPolynomial

/-! # The ingoing solution does not vanish at the future horizon
Reflect the exact polynomial equation about z=1. If its constant
coefficient vanished, regular Frobenius recursion would kill every
coefficient since the second horizon exponent has nonzero imaginary
part. The independently normalized UV coefficient excludes that. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics
open Polynomial Complex
open scoped Polynomial

def gauss (a b c:ℂ) (P:ℂ[X]):ℂ[X]:=euler c P.derivative-euler a (euler b P)
theorem gauss_eval (a b c z:ℂ) (P:ℂ[X]):
    (gauss a b c P).eval z=z*(1-z)*P.derivative.derivative.eval z+(c-(1+a+b)*z)*P.derivative.eval z-a*b*P.eval z:=by
  simp [gauss,euler,derivative_mul,derivative_add];ring
theorem gauss_reflect {a b c:ℂ} {P:ℂ[X]} (h:gauss a b c P=0):gauss a b (1+a+b-c) (P.comp (1-X))=0:=by
  apply Polynomial.funext;intro z
  have e:=congrArg (fun Q:ℂ[X]=>Q.eval (1-z)) h
  rw [gauss_eval,Polynomial.eval_zero] at e
  rw [gauss_eval,Polynomial.eval_zero];simp only [derivative_comp_one_sub_X,map_neg,derivative_comp_one_sub_X,neg_neg,
    eval_neg,eval_comp,eval_sub,eval_one,eval_X]
  linear_combination e

private theorem coeff_eul (a:ℂ) (P:ℂ[X]) (k:ℕ):(euler a P).coeff k=((k:ℂ)+a)*P.coeff k:=by
  cases k with
  | zero=>simp [euler]
  | succ k=>simp only [euler,coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative,Nat.cast_succ];ring

private theorem coeff_unique {Y:ℂ[X]} {a b c:ℂ} (eq:gauss a b c Y=0) (c0:Y.coeff 0=0)
    (nonres:∀j:ℕ,(j:ℂ)+c≠0):Y=0:=by
  have all(k:ℕ):Y.coeff k=0:=by
    induction k with
    | zero=>exact c0
    | succ k ih=>
      have E:=congrArg (fun Q:ℂ[X]=>Q.coeff k) eq
      simp only [gauss,coeff_sub,coeff_eul,coeff_derivative,ih,mul_zero,sub_zero,Polynomial.coeff_zero] at E
      have nk:(k+1:ℕ)≠0:=Nat.succ_ne_zero k
      exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (nonres k))).resolve_right (by exact_mod_cast nk)
  ext k;simpa using all k

private theorem reflected_nonzero {P:ℂ[X]} {a b c:ℂ} (eq:gauss a b c P=0) (n:P.eval 0≠0)
    (nonres:∀j:ℕ,(j:ℂ)+(1+a+b-c)≠0):P.eval 1≠0:=by
  intro zero
  have w:((P.comp (1-X)).coeff 0)=0:=by rw [coeff_zero_eq_eval_zero];simpa using zero
  have e:=coeff_unique (Y:=P.comp (1-X)) (a:=a) (b:=b) (c:=1+a+b-c) (gauss_reflect (P:=P) (a:=a) (b:=b) (c:=c) eq) w nonres
  have h:=congrArg (fun Q:ℂ[X]=>Q.eval 1) e
  exact n (by simpa using h)

theorem regular_horizon_value (m:ℕ) (b:ℂ) (nonres:∀j:ℕ,(j:ℂ)+(1-(m:ℂ)+b-2)≠0) :
    (polynomial m b).eval 1≠0:=by
  apply reflected_nonzero (a:= -(m:ℂ)) (b:=b) (c:=2)
  · exact sub_eq_zero.mpr (hypergeom_identity m b)
  · rw [boundary_polynomial];exact one_ne_zero
  · intro j;simpa only [←sub_eq_add_neg] using nonres j
#print axioms regular_horizon_value
end AdS5CFT4.Gauge.ROptics
