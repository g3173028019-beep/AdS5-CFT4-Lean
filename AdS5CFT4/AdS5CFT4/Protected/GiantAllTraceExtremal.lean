import AdS5CFT4.Protected.GiantAllTraceCut
import AdS5CFT4.Protected.GiantHHLCenterColumn
noncomputable section
namespace AdS5CFT4.Protected.GiantAllCut
open Finset MvPolynomial MeasureTheory Exterior
open AdS5CFT4.Protected.TraceSplit (P tr centerDeriv)
open AdS5CFT4.Protected.GiantHHL.Color (full_antisym actual_center)
open scoped Classical BigOperators ComplexConjugate
variable {N:ℕ}
def fNorm(N J:ℕ):ℂ:=(N.choose J*J.factorial:ℕ)
lemma norm_step(N J:ℕ):fNorm N (J+1)=(N-J:ℕ)*fNorm N J:=by
 unfold fNorm
 have h:=Nat.choose_succ_right_eq N J
 rw [Nat.factorial_succ,←Nat.mul_assoc,h]
 push_cast;ring
lemma scale_right(c:ℂ)(F G:P N):Gaussian.inner F (C c*G)=c*Gaussian.inner F G:=by
 unfold Gaussian.inner
 simp only [map_mul,eval_C]
 simp_rw [show ∀a b:ℂ,a*(c*b)=c*(a*b) by intros;ring]
 rw [integral_const_mul]
lemma nsmul_right(n:ℕ)(F G:P N):Gaussian.inner F (n • G)=(n:ℂ)*Gaussian.inner F G:=by
 rw [nsmul_eq_mul,←map_natCast (C:ℂ→+*P N),scale_right]
lemma iter_push(p:ℕ)(F:P N):centerIter (p+1) F=centerIter p (centerDeriv F):=by
 induction p with
 |zero=>rfl
 |succ p ih=>
   change centerDeriv (centerIter (p+1) F)=centerDeriv (centerIter p (centerDeriv F))
   rw [ih]
lemma iter_nsmul(p n:ℕ)(F:P N):centerIter p (n • F)=n • centerIter p F:=by
 induction p with
 |zero=>rfl
 |succ p ih=>simp only [centerIter,ih,centerDeriv,map_nsmul,Finset.smul_sum]
lemma column_alt(N J:ℕ):Alt (column N J):=full_antisym N J
/-- Each derivative eliminates one principal minor slot; the rank cutoff and exact factorial survive. -/
theorem actual_iterated_measure(N J p:ℕ):
 Gaussian.inner (column N J) (centerIter p (column N (J+p)))=fNorm N (J+p):=by
 induction p with
 |zero=>exact column_norm N J
 |succ p ih=>
   rw [iter_push,show J+(p+1)=J+p+1 by omega,actual_center,iter_nsmul,nsmul_right,ih,norm_step]
/-- Literal original trace insertion, not an assumed Pieri coefficient. The light trace has length p+1. -/
theorem actual_column_trace(N J p:ℕ):
 Gaussian.inner (tr N (p+1)*column N J) (column N (J+(p+1)))=(-1:ℂ)^p*fNorm N (J+(p+1)):=by
 rw [actual_trace_adjoint,actual_closed_alt _ (column_alt N (J+(p+1))),scale_right,actual_iterated_measure]
#print axioms actual_iterated_measure
#print axioms actual_column_trace
end AdS5CFT4.Protected.GiantAllCut
