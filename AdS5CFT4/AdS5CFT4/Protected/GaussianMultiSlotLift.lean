import AdS5CFT4.Protected.ProtectedGaussianEuler

/-! Arbitrary finite sets of flavor slots in the original complex
Gaussian polynomial measure. A derivative on an active slot of a
sum-field acts as the ordinary input derivative, and on an inactive
slot vanishes. Two sum-field lifts with a single common flavor
have exactly the original measured Gram. This extends the earlier
three-slot sharing proof without assuming Wick diagram weights. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows creation lift_X measured_lift_adjoint)
open scoped Classical ComplexConjugate
variable {N:ℕ} {κ:Type*}[Fintype κ]

abbrev PMulti(N:ℕ)(κ:Type*):=MvPolynomial (κ×Edge N) ℂ

def slotTag(a:κ):P N→ₐ[ℂ]PMulti N κ:=rename (fun e=>(a,e))
def multiSpread(S:Finset κ):P N→ₐ[ℂ]PMulti N κ:=aeval (fun e=>∑a∈S,X (a,e))

lemma slotTag_X(a:κ)(e:Edge N):slotTag a (X e)=X (a,e):=by simp [slotTag]
lemma multiSpread_X(S:Finset κ)(e:Edge N):multiSpread S (X e)=∑a∈S,X (a,e):=aeval_X _ _
lemma slotTag_diff(a b:κ)(hab:a≠b)(e:Edge N)(F:P N):
 pderiv (a,e) (slotTag b F)=0:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [slotTag]
 | add p q hp hq=>rw [map_add,map_add,hp,hq,add_zero]
 | mul_X p j hp=>rw [map_mul,pderiv_mul,hp,slotTag_X,pderiv_X];simp [Pi.single_apply,hab,Ne.symm hab]

lemma multi_spread_diff_X(S:Finset κ)(a:κ)(ha:a∈S)(e j:Edge N):
 pderiv (a,e) (multiSpread S (X j))=multiSpread S (pderiv e (X j)):=by
 rw [multiSpread_X,map_sum]
 by_cases h:e=j
 · subst j
   simp only [pderiv_X,Pi.single_apply,eq_self,ite_true]
   rw [sum_eq_single a]
   · simp [multiSpread]
   · intro b hb hba;simp [hba,Ne.symm hba]
   · exact fun H=>False.elim (H ha)
 · have E(b:κ):(pderiv (a,e)) (X (b,j):PMulti N κ)=0:=by simp [pderiv_X,h,Ne.symm h]
   simp_rw [E,sum_const_zero]
   simp [pderiv_X,h,Ne.symm h]

lemma multi_spread_diff(S:Finset κ)(a:κ)(ha:a∈S)(e:Edge N)(F:P N):
 pderiv (a,e) (multiSpread S F)=multiSpread S (pderiv e F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [multiSpread]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>
  rw [map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul,multi_spread_diff_X S a ha e j]

def multiRows(S:Finset κ)(e:Edge N)(j:κ×Edge N):ℂ:=if j.1∈S ∧ j.2=e then 1 else 0
lemma multiSpread_lift(S:Finset κ):multiSpread (N:=N) S=lift (multiRows S):=by
 apply MvPolynomial.algHom_ext;intro e
 rw [multiSpread_X,lift_X,creation,Fintype.sum_prod_type]
 have E(a:κ):(∑f:Edge N,C (multiRows S e (a,f))*X (a,f):PMulti N κ)=if a∈S then X (a,e) else 0:=by
  by_cases h:a∈S
  · rw [sum_eq_single e]
    · simp [multiRows,h]
    · intro f hf hne;simp [multiRows,h,hne]
    · simp
  · simp [multiRows,h]
 simp_rw [E]
 simp [sum_filter]

lemma multi_adjoint_coordinate(S:Finset κ)(a:κ)(e:Edge N):
 lift (adjointRows (multiRows (N:=N) S)) (X (a,e))=if a∈S then (X e:P N) else 0:=by
 rw [lift_X,creation]
 by_cases h:a∈S
 · rw [sum_eq_single e]
   · simp [adjointRows,multiRows,h]
   · intro f hf hne;simp [adjointRows,multiRows,h,Ne.symm hne]
   · simp
 · simp [adjointRows,multiRows,h]

theorem multi_shared_pair(S T:Finset κ)(a:κ)(haS:a∈S)(haT:a∈T)
 (h:∀b∈T,b∈S→b=a)(F G:P N):
 Gaussian.inner (multiSpread S F) (multiSpread T G)=Gaussian.inner F G:=by
 rw [multiSpread_lift,measured_lift_adjoint]
 have E:(lift (adjointRows (multiRows (N:=N) S))).comp (multiSpread T)=AlgHom.id ℂ (P N):=by
  apply MvPolynomial.algHom_ext;intro e
  change lift (adjointRows (multiRows S)) (multiSpread T (X e))=X e
  rw [multiSpread_X,map_sum]
  simp_rw [multi_adjoint_coordinate]
  rw [sum_eq_single a]
  · simp [haS]
  · intro b hb hba
    have H:b∉S:=fun hbS=>hba (h b hb hbS)
    simp [H]
  · exact fun H=>False.elim (H haT)
 exact congrArg (Gaussian.inner F) (congrArg (fun A:P N→ₐ[ℂ]P N=>A G) E)

#print axioms multi_spread_diff
#print axioms multi_shared_pair
end AdS5CFT4.Protected.OneBridge
