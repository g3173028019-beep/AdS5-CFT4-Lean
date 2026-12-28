import AdS5CFT4.Protected.MultiFlavorTraceJMLiteralGram
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F] {N n:ℕ}
lemma matching_general(f:Fin n→F)(s t p:P n)(u v:Coloring N n):
 entry f t v∘p=entry f s u↔ f∘p=f ∧ v=u∘⇑(p⁻¹) ∧ consistent (p⁻¹*t*p*s⁻¹) u:=by
 constructor
 · intro H
   have A:f∘p=f:=funext (fun i=>congrArg Prod.fst (congrFun H i))
   have V:v=u∘⇑(p⁻¹):=by
     funext i
     have E:=congrArg (fun q:F×(Fin N×Fin N)=>q.2.1) (congrFun H (p⁻¹ i))
     simpa [entry,Function.comp_def] using E
   have J(i:Fin n):u ((p⁻¹*t*p) i)=u (s i):=by
     have E:=congrArg (fun q:F×(Fin N×Fin N)=>q.2.2) (congrFun H i)
     rw [V] at E
     simpa [entry,Function.comp_def,Equiv.Perm.mul_apply] using E
   refine ⟨A,V,fun i=>?_⟩
   simpa [Equiv.Perm.mul_apply] using J (s⁻¹ i)
 · rintro ⟨A,V,H⟩;subst v
   funext i
   have J:u ((p⁻¹*t*p) i)=u (s i):=by simpa [Equiv.Perm.mul_apply] using H (s i)
   refine Prod.ext (congrFun A i) (Prod.ext ?_ ?_)
   · simp [entry,Function.comp_def]
   · simpa [entry,Function.comp_def,Equiv.Perm.mul_apply] using J
/-- Finite-color matching with every repeated-flavor sewing retained. -/
theorem actual_marked_repeated(N:ℕ)(f:Fin n→F)(s t:P n):
 marked N f s t=∑p:P n,if f∘p=f then count N (p⁻¹*t*p*s⁻¹) else 0:=by
 unfold marked
 apply sum_congr rfl;intro p _
 simp_rw [matching_general]
 by_cases H:f∘p=f
 · simp only [H,true_and,if_true]
   have E(u:Coloring N n):
    (∑v:Coloring N n,if v=u∘⇑(p⁻¹)∧consistent (p⁻¹*t*p*s⁻¹) u then (1:ℕ) else 0)=if consistent (p⁻¹*t*p*s⁻¹) u then 1 else 0:=by
     by_cases J:consistent (p⁻¹*t*p*s⁻¹) u <;>simp [J]
   simp_rw [E]
   rw [count];simp [Good,Fintype.card_subtype]
 · simp [H]
/-- Explicit old measured word-sewing input; unlike distinct mark lemma this includes arbitrary repeated identical joint labels. -/
def Sewasured(N:ℕ)(f:Fin n→F):Prop:=∀(s t:P n)(u v:Coloring N n),
 Gaussian.inner (wordLiteral f s u univ) (wordLiteral f t v univ)=∑p:P n,if entry f t v∘p=entry f s u then (1:ℂ) else 0
theorem actual_repeated_literal_measure(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(s t:P n):
 Gaussian.inner (traceLiteral (N:=N) f s) (traceLiteral f t)=(marked N f s t:ℂ):=by
 unfold Sewasured at S
 unfold traceLiteral
 rw [inner_sum_left]
 simp_rw [inner_sum_right,S]
 unfold marked
 push_cast
 calc _=(∑u:Coloring N n,∑p:P n,∑v:Coloring N n,if entry f t v∘p=entry f s u then (1:ℂ) else 0):=by
         apply sum_congr rfl;intro u _;rw [sum_comm]
      _=_:=by rw [sum_comm]
theorem actual_repeated_literal_gram(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(s t:P n):
 Gaussian.inner (traceLiteral (N:=N) f s) (traceLiteral f t)=∑p:P n,if f∘p=f then W N (p⁻¹*t*p*s⁻¹) else 0:=by
 rw [actual_repeated_literal_measure N f S,actual_marked_repeated]
 simp [W]
#print axioms actual_marked_repeated
#print axioms actual_repeated_literal_measure
#print axioms actual_repeated_literal_gram
end AdS5CFT4.Protected.MultiFlavorJM
