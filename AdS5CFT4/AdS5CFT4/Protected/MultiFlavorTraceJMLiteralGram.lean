import AdS5CFT4.Protected.MultiFlavorTraceJMGram
import AdS5CFT4.Protected.L5OpenMatrixNorms
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open scoped Classical BigOperators ComplexConjugate
variable {F:Type*} [Fintype F] {N n:ℕ}
abbrev PolyF(F:Type*) (N:ℕ):=MvPolynomial (F×(Fin N×Fin N)) ℂ
def wordLiteral(f:Fin n→F)(s:P n)(u:Coloring N n)(S:Finset (Fin n)):PolyF F N:=∏i∈S,X (entry f s u i)
def traceLiteral(f:Fin n→F)(s:P n):PolyF F N:=∑u:Coloring N n,wordLiteral f s u univ
lemma disjoint_derivative(f:Fin n→F)(I:Function.Injective f)(s t:P n)(u v:Coloring N n)(a:Fin n)(S:Finset (Fin n))(ha:a∉S):
 pderiv (entry f s u a) (wordLiteral f t v S)=0:=by
 induction S using Finset.induction_on with
 | empty=>simp [wordLiteral]
 | @insert i S hi ih=>
   have ni:i≠a:=by intro h;subst i;exact ha (mem_insert_self _ _)
   have E:entry f t v i≠entry f s u a:=fun H=>ni (I (congrArg Prod.fst H))
   have haS:a∉S:=fun H=>ha (mem_insert_of_mem H)
   have J:=ih haS
   change pderiv (entry f s u a) (∏j∈S,X (entry f t v j))=0 at J
   rw [wordLiteral,prod_insert hi,pderiv_mul,pderiv_X_of_ne E,J]
   simp
/-- All contractions are measured by actual creation/annihilation; independent flavor makes the word squarefree. -/
theorem actual_word_literal_pair(f:Fin n→F)(I:Function.Injective f)(s t:P n)(u v:Coloring N n)(S:Finset (Fin n)):
 Gaussian.inner (wordLiteral f s u S) (wordLiteral f t v S)=if ∀i∈S,entry f t v i=entry f s u i then 1 else 0:=by
 induction S using Finset.induction_on with
 | empty=>simp [wordLiteral,Gaussian.inner]
 | @insert a S ha ih=>
   have D:=disjoint_derivative f I s t u v a S ha
   change pderiv (entry f s u a) (∏j∈S,X (entry f t v j))=0 at D
   simp only [wordLiteral,prod_insert ha]
   rw [actual_adjoint,pderiv_mul,D,mul_zero,add_zero]
   by_cases h:entry f t v a=entry f s u a
   · rw [h,pderiv_X_self,one_mul]
     change Gaussian.inner (wordLiteral f s u S) (wordLiteral f t v S)=_
     rw [ih];simp [h,forall_mem_insert]
   · rw [pderiv_X_of_ne h,zero_mul]
     simp [h,Gaussian.inner_coeff,forall_mem_insert]
lemma marked_one(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(s t:P n):
 marked N f s t=∑u:Coloring N n,∑v:Coloring N n,if entry f t v=entry f s u then 1 else 0:=by
 unfold marked
 rw [sum_eq_single 1]
 · simp [Function.comp_def]
 · intro p _ hp;apply sum_eq_zero;intro u _;apply sum_eq_zero;intro v _
   have E:¬entry f t v∘p=entry f s u:=fun H=>hp (matching_perm f I s t p u v H)
   simp [E]
 · simp
theorem actual_literal_marked(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(s t:P n):
 Gaussian.inner (traceLiteral (N:=N) f s) (traceLiteral f t)=(marked N f s t:ℂ):=by
 rw [marked_one N f I s t]
 simp only [traceLiteral,inner_sum_left,inner_sum_right,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,actual_word_literal_pair f I]
 conv_lhs=>rw [sum_comm]
 apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
 have E:(∀i∈(univ:Finset (Fin n)),entry f t v i=entry f s u i)↔entry f t v=entry f s u:=by simp only [mem_univ,true_implies,funext_iff]
 by_cases h:entry f t v=entry f s u
 · rw [if_pos (E.mpr h),if_pos h]
 · rw [if_neg (fun H=>h (E.mp H)),if_neg h]
#print axioms actual_word_literal_pair
#print axioms actual_literal_marked
end AdS5CFT4.Protected.MultiFlavorJM
