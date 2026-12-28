import AdS5CFT4.Perturbative.XXXABABaxter
import AdS5CFT4.Perturbative.TransferSpectralJet
import Mathlib.Algebra.Polynomial.Roots

/-! Restore the actual polynomial Baxter equation, including external
spectral parameters equal to roots. The transfer polynomial is the
original R row over ℂ[X], not an interpolated eigenvalue. Equality
off the finite root set implies true polynomial equality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix Finset Polynomial

def qPoly(s:Finset ℂ)(δ:ℂ):Polynomial ℂ:=∏v∈s,(X+C (δ-v))
def tVecPoly(n:ℕ)(s:Finset ℂ)(x:Row n):Polynomial ℂ:=
    ∑y:Row n,transfer (X:Polynomial ℂ) n x y*C (betheVec n s y)

theorem eval_qPoly(s:Finset ℂ)(δ u:ℂ):(qPoly s δ).eval u=baxterQ s (u+δ):=by
  unfold qPoly baxterQ
  simp only [Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  apply Finset.prod_congr rfl
  intro v V;ring

theorem eval_transfer_poly(n:ℕ)(u:ℂ)(x y:Row n):
    (transfer (X:Polynomial ℂ) n x y).eval u=transfer u n x y:=by
  have H:=congrArg (fun A:Matrix (Row n) (Row n) ℂ=>A x y)
      (map_transfer (Polynomial.evalRingHom u) (X:Polynomial ℂ) n)
  simpa [Matrix.map_apply] using H

theorem eval_tVec(n:ℕ)(s:Finset ℂ)(x:Row n)(u:ℂ):
    (tVecPoly n s x).eval u=(transfer u n*ᵥbetheVec n s) x:=by
  unfold tVecPoly
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,eval_transfer_poly,
    Matrix.mulVec,dotProduct]

theorem actual_poly_TQ(n:ℕ)(s:Finset ℂ)(H:BetheEq n s)(x:Row n):
    qPoly s 0*tVecPoly n s x=
      ((X+1)^n*qPoly s (-1)+X^n*qPoly s 1)*C (betheVec n s x):=by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Finset.finite_toSet s).infinite_compl).mono
  intro u U
  have U':u∉s:=U
  have E:=congrArg (fun f:Row n→ℂ=>f x) (actual_Baxter_TQ n s H u U')
  simpa [eval_qPoly,eval_tVec,sub_eq_add_neg,Pi.smul_apply,smul_eq_mul] using E

theorem true_Baxter_all_spectral(n:ℕ)(s:Finset ℂ)(H:BetheEq n s)(u:ℂ):
    baxterQ s u • (transfer u n*ᵥbetheVec n s)=
      ((u+1)^n*baxterQ s (u-1)+u^n*baxterQ s (u+1)) • betheVec n s:=by
  funext x
  have E:=congrArg (Polynomial.eval u) (actual_poly_TQ n s H x)
  simpa [eval_qPoly,eval_tVec,sub_eq_add_neg,Pi.smul_apply,smul_eq_mul] using E

theorem derivative_tVec_zero(n:ℕ)(s:Finset ℂ)(x:Row n):
    (tVecPoly n s x).derivative.eval 0=(transferDerivative ℂ n*ᵥbetheVec n s) x:=by
  unfold tVecPoly transferDerivative
  simp [Polynomial.derivative_sum,Polynomial.derivative_mul,Polynomial.eval_finsetSum,Matrix.mulVec,dotProduct]

#print axioms actual_poly_TQ
#print axioms true_Baxter_all_spectral
#print axioms derivative_tVec_zero
end AdS5CFT4.Perturbative.XXX.ABA
