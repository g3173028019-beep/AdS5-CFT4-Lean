import AdS5CFT4.Protected.ColorLoops
import AdS4CFT3.M2AllRankProtectedCrossSewing
/-! Three independent species on the actual finite colour Gaussian.
Two species are auxiliary one-particle markers: for the intended
sector each occurs exactly once, so their contractions can be
identified separately with the two distinct-spin exterior CAR.
The universal formula extends the two-species trace result, using
the same measured inventory and colour-loop counting, not new weights. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeSpecies
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly EdgeColor wordExponent)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (word_product)
open AdS5CFT4.Protected
open MvPolynomial Finset MeasureTheory Complex
open scoped Classical ComplexConjugate
variable {n N:ℕ}
def tag(f:Fin 3)(i:Fin N):Fin (3*N):=finProdFinEquiv (f,i)
lemma tag_eq(f g:Fin 3)(i j:Fin N):tag f i=tag g j↔f=g ∧ i=j:=by
 unfold tag;rw [finProdFinEquiv.injective.eq_iff];simp
def painted(f:Fin 3)(e:EdgeColor N):EdgeColor (3*N):=(tag f e.1,tag f e.2)
lemma painted_eq(f g:Fin 3)(e h:EdgeColor N):painted f e=painted g h↔f=g ∧ e=h:=by
 simp only [painted,Prod.ext_iff,tag_eq];tauto
def tagged(f:Fin n→Fin 3)(s:TraceType n)(u:Coloring N n):EdgeWord (3*N) n:=fun i=>painted (f i) (edgeWord s u i)
def operator(f:Fin n→Fin 3)(s:TraceType n):MatrixPoly (3*N):=
 ∑u:Coloring N n,∏i:Fin n,X (tagged f s u i)
lemma eval_operator(f:Fin n→Fin 3)(s:TraceType n)(M:EdgeColor (3*N)→ℂ):
 eval M (operator f s)=∑u:Coloring N n,Gaussian.wave (wordExponent (tagged f s u)) M:=by
 simp only [operator,word_product,map_sum,eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Gaussian.wave]
lemma match_iff(f g:Fin n→Fin 3)(s t p:TraceType n)(u v:Coloring N n):
 tagged g t v ∘ p=tagged f s u↔g ∘ p=f ∧ edgeWord t v ∘ p=edgeWord s u:=by
 simp only [funext_iff,Function.comp_apply,tagged,painted_eq,forall_and]
lemma match_sum(f g:Fin n→Fin 3)(s t p:TraceType n):
 (∑u:Coloring N n,∑v:Coloring N n,if tagged g t v ∘ p=tagged f s u then (1:ℂ) else 0)=
 if g ∘ p=f then (N:ℂ)^(ColorLoops.cycles (ColorLoops.loopPerm s t p)) else 0:=by
 by_cases h:g ∘ p=f
 · simp only [match_iff,h,true_and,ite_true]
   exact_mod_cast ColorLoops.single_match_sum N s t p
 · simp [match_iff,h]
theorem measured_three_species(f g:Fin n→Fin 3)(s t:TraceType n):
 Gaussian.inner (operator (N:=N) f s) (operator g t)=
 ∑p:TraceType n,if g ∘ p=f then (N:ℂ)^(ColorLoops.cycles (ColorLoops.loopPerm s t p)) else 0:=by
 simp_rw [Gaussian.inner,eval_operator,map_sum,Finset.sum_mul,Finset.mul_sum]
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>
   Gaussian.integrable_wave (wordExponent (tagged f s u)) (wordExponent (tagged g t v))))]
 simp_rw [integral_finsetSum _ (fun v _=>Gaussian.integrable_wave _ (wordExponent (tagged g t v))),
   MeasuredWick.word_expectation,symCount,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
 conv_lhs =>
   enter [2,u]
   rw [Finset.sum_comm]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl (fun p _=>match_sum f g s t p)
end AdS5CFT4.Protected.Gaugino.ThreeSpecies
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.measured_three_species
