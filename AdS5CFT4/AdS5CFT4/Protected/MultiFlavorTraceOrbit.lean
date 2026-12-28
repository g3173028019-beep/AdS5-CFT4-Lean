import AdS5CFT4.Protected.MultiFlavorTraceGram
import Mathlib.Algebra.MvPolynomial.Funext
/-! Flavor-preserving conjugacy invariance and the literal
coefficient inventory of the original trace polynomial. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial MeasureTheory
open AdS5CFT4.Protected.ColorLoops
open AdS5CFT4.Protected.FlavorWick (exponents actual_wave exp_iff)
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def move(p:TraceType n):Coloring N n≃Coloring N n where
 toFun u:=u∘p.symm
 invFun v:=v∘p
 left_inv u:=by funext i;simp
 right_inv v:=by funext i;simp

def sameOrbit(f:Fin n→F)(s t:TraceType n):Prop:=
 ∃p:TraceType n,f∘p=f∧loopPerm s t p=1

lemma move_matches(f:Fin n→F)(s t p:TraceType n)(hf:f∘p=f)(h:loopPerm s t p=1)(u:Coloring N n):
 edge f t (move p u) ∘p=edge f s u:=by
 rw [actual_matching,matching_iff]
 exact ⟨hf,rfl,by rw [h];intro i;rfl⟩

lemma same_word(f:Fin n→F)(s t p:TraceType n)(hf:f∘p=f)(h:loopPerm s t p=1)(u:Coloring N n):
 word f s u=word f t (move p u):=by
 unfold word
 conv_rhs=>rw [←Equiv.prod_comp p]
 apply prod_congr rfl
 intro i _
 exact congrArg X (congrFun (move_matches f s t p hf h u) i).symm

theorem orbit_trace(f:Fin n→F)(s t:TraceType n)(H:sameOrbit f s t):
 trace (N:=N) f s=trace f t:=by
 obtain ⟨p,hf,hp⟩:=H
 unfold trace
 conv_rhs=>rw [←Equiv.sum_comp (move (N:=N) p)]
 apply sum_congr rfl
 intro u _
 exact same_word f s t p hf hp u

theorem literal_monomial(f:Fin n→F)(s:TraceType n)(u:Coloring N n):
 word f s u=monomial (exponents (edge f s u)) (1:ℂ):=by
 apply MvPolynomial.funext
 intro z
 unfold word
 rw [map_prod,eval_monomial]
 simp only [eval_X,one_mul]
 have H:(Finsupp.prod (exponents (edge f s u)) fun a b=>z a^b)=Gaussian.wave (exponents (edge f s u)) z:=by
   unfold Gaussian.wave
   exact Finsupp.prod_fintype _ _ (fun _=>pow_zero _)
 rw [H,actual_wave]

theorem actual_coeff(f:Fin n→F)(s:TraceType n)(d:Label F N→₀ℕ):
 (trace f s).coeff d=(∑u:Coloring N n,if exponents (edge f s u)=d then (1:ℂ) else 0):=by
 unfold trace
 simp only [literal_monomial,coeff_sum,coeff_monomial]
 apply sum_congr rfl
 intro u _
 by_cases H:exponents (edge f s u)=d
 · simp [H]
 · simp [H,Ne.symm H]

#print axioms orbit_trace
#print axioms literal_monomial
#print axioms actual_coeff
end AdS5CFT4.Protected.MultiFlavorTrace
