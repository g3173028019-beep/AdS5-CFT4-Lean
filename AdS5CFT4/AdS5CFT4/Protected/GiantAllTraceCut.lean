import AdS5CFT4.Protected.QuadraticTraceSplit
noncomputable section
namespace AdS5CFT4.Protected.GiantAllCut
open Finset MvPolynomial Matrix
open AdS5CFT4.Protected.TraceSplit (P mat tr centerDeriv)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open scoped Classical BigOperators
variable {N:ℕ}
def Alt(F:P N):Prop:=∀a b c d:Fin N,pderiv (c,d) (pderiv (a,b) F)= -pderiv (a,d) (pderiv (c,b) F)
lemma deriv_alt(F:P N)(H:Alt F)(e:Fin N×Fin N):Alt (pderiv e F):=by
 intro a b c d
 rw [pderiv_comm (a,b) e,pderiv_comm (c,d) e,H a b c d,map_neg,pderiv_comm e (a,d),pderiv_comm e (c,b)]
lemma center_alt(F:P N)(H:Alt F):Alt (centerDeriv F):=by
 intro a b c d
 simp only [centerDeriv,map_sum,←sum_neg_distrib]
 apply sum_congr rfl;intro i _;exact deriv_alt F H (i,i) a b c d
def centerIter : ℕ→P N→P N
 | 0, F => F
 | p+1, F => centerDeriv (centerIter p F)
lemma iter_alt(F:P N)(H:Alt F)(p:ℕ):Alt (centerIter p F):=by
 induction p with
 | zero=>exact H
 | succ p ih=>exact center_alt _ ih
def openCut : ℕ→Fin N→Fin N→P N→P N
 | 0, i, j, F => pderiv (i,j) F
 | p+1, i, j, F => ∑k:Fin N,pderiv (k,j) (openCut p i k F)
/-- Literal open matrix word of length p+1, with all Gaussian derivatives in their actual order. -/
theorem actual_open_adjoint(p:ℕ)(i j:Fin N)(Q F:P N):
 Gaussian.inner (((mat N)^(p+1)) i j*Q) F=Gaussian.inner Q (openCut p i j F):=by
 induction p generalizing i j Q F with
 | zero=>simp only [Nat.zero_add,pow_one,mat,openCut];exact actual_adjoint _ _ _
 | succ p ih=>
   rw [pow_succ,Matrix.mul_apply,sum_mul,inner_sum_left,openCut,inner_sum_right]
   apply sum_congr rfl;intro k _
   rw [mul_assoc,ih]
   exact actual_adjoint _ _ _
theorem actual_trace_adjoint(p:ℕ)(Q F:P N):
 Gaussian.inner (tr N (p+1)*Q) F=Gaussian.inner Q (∑i:Fin N,openCut p i i F):=by
 simp only [tr,Matrix.trace,Matrix.diag,sum_mul,inner_sum_left,inner_sum_right,actual_open_adjoint]
/-- Opening one more cyclic edge crosses one alternating row pair. -/
theorem actual_open_alt(F:P N)(H:Alt F)(p:ℕ)(i j:Fin N):
 openCut p i j F=C ((-1:ℂ)^p)*pderiv (i,j) (centerIter p F):=by
 induction p generalizing i j with
 | zero=>simp [openCut,centerIter]
 | succ p ih=>
   have E:=iter_alt F H p
   calc
    openCut (p+1) i j F=C ((-1:ℂ)^p)*∑k:Fin N,pderiv (k,j) (pderiv (i,k) (centerIter p F)):=by
     rw [openCut];simp only [ih,pderiv_C_mul,mul_sum]
    _=C ((-1:ℂ)^p)*(-pderiv (i,j) (centerIter (p+1) F)):=by
     have Z(k:Fin N):pderiv (k,j) (pderiv (i,k) (centerIter p F))= -pderiv (i,j) (pderiv (k,k) (centerIter p F)):=E i k k j
     rw [centerIter]; simp_rw [Z,centerDeriv,map_sum,sum_neg_distrib]
    _=C ((-1:ℂ)^(p+1))*pderiv (i,j) (centerIter (p+1) F):=by
     rw [pow_succ,map_mul,map_neg,map_one];ring
theorem actual_closed_alt(F:P N)(H:Alt F)(p:ℕ):
 (∑i:Fin N,openCut p i i F)=C ((-1:ℂ)^p)*centerIter (p+1) F:=by
 simp_rw [actual_open_alt F H,←mul_sum];rfl
#print axioms actual_open_adjoint
#print axioms actual_trace_adjoint
#print axioms actual_open_alt
#print axioms actual_closed_alt
end AdS5CFT4.Protected.GiantAllCut
