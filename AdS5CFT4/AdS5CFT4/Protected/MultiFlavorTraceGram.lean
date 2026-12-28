import AdS5CFT4.Protected.FlavorWickWords
import AdS5CFT4.Protected.ColorLoops
import AdS5CFT4.Perturbative.BargmannTransport
/-! Actual all-charge, all-flavor permutation trace network
with the original independent ordered complex matrix entries.
Every Wick sewing must preserve the fixed flavor assignment.
No planar simplification, distinct-color assumption or Young
basis assumption is used for the exact finite-rank Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial MeasureTheory
open AdS5CFT4.Protected.FlavorWick (sew actual_sewing)
open AdS5CFT4.Protected.ColorLoops
open AdS5CFT4.Perturbative.BargmannTransport
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical ComplexConjugate
variable {F:Type*}[Fintype F]{n N:ℕ}
abbrev Label(F:Type*)(N:ℕ):=F×(Fin N×Fin N)
abbrev P(F:Type*)(N:ℕ):=MvPolynomial (Label F N) ℂ

def edge(f:Fin n→F)(s:TraceType n)(u:Coloring N n)(i:Fin n):Label F N:=(f i,edgeWord s u i)

def word(f:Fin n→F)(s:TraceType n)(u:Coloring N n):P F N:=∏i:Fin n,X (edge f s u i)

def trace(f:Fin n→F)(s:TraceType n):P F N:=∑u:Coloring N n,word f s u

lemma measured_word_pair(f:Fin n→F)(s t:TraceType n)(u v:Coloring N n):
 Gaussian.inner (word f s u) (word f t v)=(sew (edge f t v) (edge f s u):ℂ):=by
 unfold Gaussian.inner word
 simp only [map_prod,eval_X]
 simpa only [map_prod] using actual_sewing (edge f t v) (edge f s u)

theorem actual_matching(f:Fin n→F)(s t p:TraceType n)(u v:Coloring N n):
 edge f t v ∘ p=edge f s u↔f∘p=f ∧ edgeWord t v ∘ p=edgeWord s u:=by
 constructor
 · intro H
   exact ⟨funext (fun i=>congrArg Prod.fst (congrFun H i)),
     funext (fun i=>congrArg Prod.snd (congrFun H i))⟩
 · rintro ⟨A,B⟩
   funext i
   exact Prod.ext (congrFun A i) (congrFun B i)

theorem actual_colored_count(f:Fin n→F)(s t p:TraceType n):
 (∑u:Coloring N n,∑v:Coloring N n,if edge f t v ∘ p=edge f s u then (1:ℕ) else 0)=
 if f∘p=f then N^(cycles (loopPerm s t p)) else 0:=by
 by_cases H:f∘p=f
 · simp only [actual_matching,H,true_and,ite_true,single_match_sum]
 · simp [actual_matching,H]

theorem all_flavor_gram(f:Fin n→F)(s t:TraceType n):
 Gaussian.inner (trace (N:=N) f s) (trace f t)=
 ∑p:TraceType n,if f∘p=f then (N:ℂ)^(cycles (loopPerm s t p)) else 0:=by
 unfold trace
 simp only [inner_sum_left,inner_sum_right,measured_word_pair,sew,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
 conv_lhs=>enter [2,u];rw [Finset.sum_comm]
 rw [Finset.sum_comm]
 apply sum_congr rfl
 intro p _
 have H:=congrArg (fun a:ℕ=>(a:ℂ)) (actual_colored_count (N:=N) f s t p)
 rw [Finset.sum_comm]
 simpa using H

#print axioms actual_matching
#print axioms all_flavor_gram
end AdS5CFT4.Protected.MultiFlavorTrace
