import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
import AdS5CFT4.Protected.IndependentLightCommutatorSum
/-! Exact Gaussian covariance of the literal squared matrix,
not independent square-entry random variables. The second
Wick channel is precisely the rank-one center mode. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian
open scoped Classical ComplexConjugate
variable {n:ℕ}
def squareEntry(x:Fin n×Fin n→ℂ)(i j:Fin n):ℂ:=(light x*light x) i j

lemma square_expansion(x:Fin n×Fin n→ℂ)(i j:Fin n):
 squareEntry x i j=∑a:Fin n,x (i,a)*x (a,j):=by simp [squareEntry,light,Matrix.mul_apply]

lemma direct_count(i j k l:Fin n):
 (∑a:Fin n,∑b:Fin n,if (i,a)=(k,b)∧(a,j)=(b,l) then (1:ℂ) else 0)=
 if i=k∧j=l then (n:ℂ) else 0:=by
 by_cases I:i=k <;>by_cases J:j=l
 · subst k;subst l;simp
 · simp [Prod.mk.injEq,I,J]
 · simp [Prod.mk.injEq,I,J]
 · simp [Prod.mk.injEq,I,J]

lemma exchange_count(i j k l:Fin n):
 (∑a:Fin n,∑b:Fin n,if (i,a)=(b,l)∧(a,j)=(k,b) then (1:ℂ) else 0)=
 if i=j∧k=l then (1:ℂ) else 0:=by
 have E(a b:Fin n):((i,a)=(b,l)∧(a,j)=(k,b))↔(a=k∧b=i∧i=j∧k=l):=by
   simp only [Prod.mk.injEq]
   constructor <;>intro h <;>aesop
 simp_rw [E]
 by_cases I:i=j <;>by_cases J:k=l <;>simp [I,J,ite_and]

theorem actual_square_covariance(i j k l:Fin n):
 Integrable (fun x=>conj (squareEntry x i j)*squareEntry x k l) (ensemble (Fin n×Fin n)) ∧
 (∫x,conj (squareEntry x i j)*squareEntry x k l ∂ensemble (Fin n×Fin n))=
 (if i=k∧j=l then (n:ℂ) else 0)+(if i=j∧k=l then 1 else 0):=by
 have E(x:Fin n×Fin n→ℂ):
    conj (squareEntry x i j)*squareEntry x k l=
    ∑a:Fin n,∑b:Fin n,conj (x (i,a)*x (a,j))*(x (k,b)*x (b,l)):=by
   rw [square_expansion,square_expansion,map_sum,sum_mul]
   simp_rw [mul_sum]
 simp_rw [E]
 have I(a b:Fin n):= (quadratic_entry_pair (i,a) (a,j) (k,b) (b,l)).1
 refine ⟨integrable_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>I a b)),?_⟩
 rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>I a b))]
 simp_rw [integral_finsetSum _ (fun b _=>I _ b),(quadratic_entry_pair _ _ _ _).2,sum_add_distrib]
 exact congrArg₂ (·+·) (direct_count i j k l) (exchange_count i j k l)

#print axioms actual_square_covariance
end AdS5CFT4.Protected.IndependentLight
