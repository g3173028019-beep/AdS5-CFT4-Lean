import AdS5CFT4.Protected.AllBridgeGaussianTransport
import Mathlib.Algebra.Polynomial.Derivative

/-! The physical polarized holomorphic trace polynomial evaluated
on an actual matrix line A+tB. This defines the *entire polynomial*
as a literal substitution. Its derivative chain is then proven
from MvPolynomial's coordinate derivatives, not prescribed by the
desired bridge coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open scoped Classical Polynomial
variable {N:ℕ}

def linePoly(a b:Edge N→ℂ):P N→+* ℂ[X]:=
 MvPolynomial.eval₂Hom Polynomial.C (fun e=>Polynomial.C (a e)+Polynomial.X*Polynomial.C (b e))

lemma linePoly_X(a b:Edge N→ℂ)(e:Edge N):
 linePoly a b (X e)=Polynomial.C (a e)+Polynomial.X*Polynomial.C (b e):=by simp [linePoly]
lemma linePoly_C(a b:Edge N→ℂ)(c:ℂ):linePoly a b (C c)=Polynomial.C c:=by simp [linePoly]

theorem literal_line_eval(S:P N)(a b:Edge N→ℂ)(t:ℂ):
 (linePoly a b S).eval t=directionalValue S a b t:=by
 induction S using MvPolynomial.induction_on with
 | C c=>simp [linePoly_C,directionalValue]
 | add F G ihF ihG=>simp only [map_add,Polynomial.eval_add,ihF,ihG,directionalValue]
 | mul_X F e ih=>simp only [map_mul,Polynomial.eval_mul,ih,linePoly_X,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,directionalValue,eval_X]

theorem line_poly_derivative(S:P N)(a b:Edge N→ℂ):
 Polynomial.derivative (linePoly a b S)=
 ∑e:Edge N,Polynomial.C (b e)*linePoly a b (pderiv e S):=by
 induction S using MvPolynomial.induction_on with
 | C c=>simp [linePoly_C]
 | add F G ihF ihG=>simp only [map_add,Polynomial.derivative_add,ihF,ihG,mul_add,sum_add_distrib]
 | mul_X F j ih=>
  have J:Polynomial.derivative (linePoly a b (X j))=Polynomial.C (b j):=by
   rw [linePoly_X];simp
  rw [map_mul,Polynomial.derivative_mul,ih,J]
  simp only [pderiv_mul,map_add,map_mul,mul_add,sum_add_distrib]
  have L:(∑e:Edge N,Polynomial.C (b e)*(linePoly a b (pderiv e F)*linePoly a b (X j)))=
    (∑e:Edge N,Polynomial.C (b e)*linePoly a b (pderiv e F))*linePoly a b (X j):=by
   rw [sum_mul];apply sum_congr rfl;intro e he;ring
  have R:(∑e:Edge N,Polynomial.C (b e)*(linePoly a b F*linePoly a b (pderiv e (X j))))=
    linePoly a b F*Polynomial.C (b j):=by
   rw [sum_eq_single j]
   · simp [pderiv_X,Pi.single_apply];ring
   · intro e he hne;simp [pderiv_X,Pi.single_apply,hne,Ne.symm hne]
   · simp
  rw [L,R]

/-- Iterated derivative as the genuine sum of all k ordered
directions, with one original coordinate factor per step. -/
theorem iter_line_poly_derivative(k:ℕ)(S:P N)(a b:Edge N→ℂ):
 (Polynomial.derivative^[k]) (linePoly a b S)=
 ∑es:Fin k→Edge N,(∏j:Fin k,Polynomial.C (b (es j)))*linePoly a b (seqDeriv (List.ofFn es) S):=by
 induction k generalizing S with
 | zero=>simp [seqDeriv]
 | succ k IH=>
  rw [Function.iterate_succ_apply,line_poly_derivative,Polynomial.iterate_derivative_sum]
  simp_rw [Polynomial.iterate_derivative_C_mul,IH,Finset.mul_sum]
  rw [tuple_sum_succ k]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,List.ofFn_cons,seqDeriv,mul_assoc]

theorem literal_k_coefficient(k:ℕ)(S:P N)(a b:Edge N→ℂ):
 (k.factorial:ℂ)*(linePoly a b S).coeff k=
 ∑es:Fin k→Edge N,(∏j:Fin k,b (es j))*eval a (seqDeriv (List.ofFn es) S):=by
 have H:=congrArg (fun p:ℂ[X]=>p.coeff 0) (iter_line_poly_derivative k S a b)
 rw [Polynomial.coeff_iterate_derivative,zero_add,Nat.descFactorial_self,nsmul_eq_mul] at H
 have C0(p:ℂ[X]):p.coeff 0=p.eval 0:=Polynomial.coeff_zero_eq_eval_zero p
 rw [C0] at H
 simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_C,literal_line_eval,directionalValue,zero_mul,add_zero] at H
 exact H

#print axioms literal_line_eval
#print axioms line_poly_derivative
#print axioms iter_line_poly_derivative
#print axioms literal_k_coefficient
end AdS5CFT4.Protected.OneBridge
