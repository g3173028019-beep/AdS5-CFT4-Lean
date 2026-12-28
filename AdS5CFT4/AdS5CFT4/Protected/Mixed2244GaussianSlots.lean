import AdS5CFT4.Protected.TracelessQuadraticLower
import AdS5CFT4.Protected.BargmannLinearAdjoint

/-! Three independent matrix Gaussian labels X,Y,Z for the crossed
2244 channel with no 12 propagators. The short legs are T₂(Y)
and its conjugate T₂(X); the long legs depend on X+Z and Y+Z.
All legs refer to their original traceless polynomial as appropriate.
This is an actual word/polynomial measure, not a formal diagram weight. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows creation lift_X measured_lift_adjoint)
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev P3(N:ℕ):=MvPolynomial (Fin 3×Edge N) ℂ

def tag (a:Fin 3):P N→ₐ[ℂ]P3 N:=rename (fun e=>(a,e))
def spread (a:Fin 3):P N→ₐ[ℂ]P3 N:=aeval (fun e=>X (a,e)+X (2,e))

lemma tag_X(a:Fin 3)(e:Edge N):tag a (X e)=X (a,e):=by simp [tag]
lemma spread_X(a:Fin 3)(e:Edge N):spread a (X e)=X (a,e)+X (2,e):=aeval_X _ _
lemma tag_diff(a b:Fin 3)(hab:a≠b)(e:Edge N)(F:P N):
 pderiv (a,e) (tag b F)=0:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [tag]
 | add p q hp hq=>rw [map_add,map_add,hp,hq,add_zero]
 | mul_X p j hp=>rw [map_mul,pderiv_mul,hp,tag_X,pderiv_X];simp [Pi.single_apply,hab,Ne.symm hab]

lemma spread_diff(a:Fin 3)(ha:a≠2)(e:Edge N)(F:P N):
 pderiv (a,e) (spread a F)=spread a (pderiv e F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [spread]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>
  rw [map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
  simp only [spread_X,map_add,pderiv_X]
  by_cases h:e=j
  · subst j;simp [Pi.single_apply,ha,Ne.symm ha,spread]
  · simp [Pi.single_apply,h,Ne.symm h,ha,Ne.symm ha,spread]

lemma partial_diff(a b:Fin 3)(ha:a≠2)(hab:a≠b)(e:Edge N)(H F:P N):
 pderiv (a,e) (tag b H*spread a F)=tag b H*spread a (pderiv e F):=by
 rw [pderiv_mul,tag_diff a b hab,spread_diff a ha,zero_mul,zero_add]

def spreadRows(a:Fin 3)(e:Edge N)(j:Fin 3×Edge N):ℂ:=
 (if j=(a,e) then 1 else 0)+(if j=((2:Fin 3),e) then 1 else 0)
lemma spread_eq_lift(a:Fin 3):spread (N:=N) a=lift (spreadRows a):=by
 apply MvPolynomial.algHom_ext;intro e
 rw [spread_X,lift_X,creation]
 have E(j:Fin 3×Edge N):C (spreadRows a e j)*(X j:P3 N)=(if j=(a,e) then X j else 0)+(if j=(2,e) then X j else 0):=by
  by_cases h:j=(a,e) <;>by_cases k:j=(2,e) <;>simp [spreadRows,h,k,map_add,add_mul,map_ofNat]
 simp only [E,sum_add_distrib]
 simp

lemma adjoint_spread_other(e:Edge N):
 lift (adjointRows (spreadRows (N:=N) 1)) (spread (N:=N) 0 (X e))=X e:=by
 rw [spread_X,map_add,lift_X,lift_X,creation,creation]
 simp only [adjointRows,spreadRows]
 have E(j:Edge N):conj ((if ((0:Fin 3),e)=(1,j) then 1 else 0)+(if ((0:Fin 3),e)=(2,j) then 1 else 0))=0:=by simp
 have F(j:Edge N):conj ((if ((2:Fin 3),e)=(1,j) then 1 else 0)+(if ((2:Fin 3),e)=(2,j) then 1 else 0))=(if j=e then 1 else 0):=by
  by_cases h:j=e
  · subst j;simp
  · simp [h,Ne.symm h]
 simp only [E,F,apply_ite,map_zero,map_one,one_mul,zero_mul,sum_const_zero,zero_add]
 simp

theorem shared_flavor_pair(F G:P N):Gaussian.inner (spread 1 F) (spread 0 G)=Gaussian.inner F G:=by
 rw [spread_eq_lift,measured_lift_adjoint]
 have E:(lift (adjointRows (spreadRows (N:=N) 1))).comp (spread 0)=AlgHom.id ℂ (P N):=by
  apply MvPolynomial.algHom_ext;intro e;exact adjoint_spread_other e
 have H:=congrArg (fun A:P N→ₐ[ℂ]P N=>A G) E
 exact congrArg (Gaussian.inner F) H

#print axioms shared_flavor_pair
#print axioms partial_diff
end AdS5CFT4.Protected.OneBridge
