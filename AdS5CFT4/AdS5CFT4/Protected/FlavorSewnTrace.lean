import AdS5CFT4.Protected.FlavorWickWords

/-! A general exact finite-rank identity useful for nonextremal
three-points with one bridge between the two short traces:
summing the outgoing flavor word removes the flavor restriction
from the measured two-trace sewing, with exactly one outgoing
flavor assignment per original Wick permutation. This is a true
Gaussian equality before any planar or large-charge limit. -/
noncomputable section
namespace AdS5CFT4.Protected.FlavorWick
open MvPolynomial Finset MeasureTheory
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring EdgeWord edgeWord symCount traceFeature sewnPair)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor literalTrace)
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag bag_permute)
open scoped Classical ComplexConjugate
variable {κ:Type*}[Fintype κ] {N n:ℕ}

def colored(f:Fin n→κ)(s:TraceType n)(u:Coloring N n):Fin n→κ×EdgeColor N:=
 fun i=>(f i,edgeWord s u i)
def flavoredTrace(f:Fin n→κ)(s:TraceType n):MvPolynomial (κ×EdgeColor N) ℂ:=
 ∑u:Coloring N n,monomial (exponents (colored f s u)) 1

lemma eval_flavored(f:Fin n→κ)(s:TraceType n)(X:κ×EdgeColor N→ℂ):
 eval X (flavoredTrace (N:=N) f s)=∑u:Coloring N n,∏i:Fin n,X (colored f s u i):=by
 unfold flavoredTrace
 rw [map_sum]
 apply sum_congr rfl
 intro u hu
 rw [eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
 change Gaussian.wave (exponents (colored f s u)) X=_
 exact actual_wave _ _

theorem actual_flavored_pair(f g:Fin n→κ)(s t:TraceType n):
 Gaussian.inner (flavoredTrace (N:=N) g s) (flavoredTrace f t)=
 ∑u:Coloring N n,∑v:Coloring N n,(sew (colored f t v) (colored g s u):ℂ):=by
 simp_rw [Gaussian.inner,eval_flavored,map_sum,Finset.sum_mul,Finset.mul_sum]
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>actual_L1 _ _))]
 simp_rw [integral_finsetSum _ (fun v _=>actual_L1 _ _),actual_sewing]

lemma colored_match(f g:Fin n→κ)(s t:TraceType n)(u v:Coloring N n)(p:TraceType n):
 colored f t v∘p=colored g s u↔f∘p=g∧edgeWord t v∘p=edgeWord s u:=by
 constructor
 · intro h
   exact ⟨funext fun i=>congrArg Prod.fst (congrFun h i),funext fun i=>congrArg Prod.snd (congrFun h i)⟩
 · rintro ⟨a,b⟩
   funext i;exact Prod.ext (congrFun a i) (congrFun b i)

theorem sum_sew_flavors(f:Fin n→κ)(s t:TraceType n)(u v:Coloring N n):
 (∑g:Fin n→κ,sew (colored f t v) (colored g s u))=
 ∑p:TraceType n,if edgeWord t v∘p=edgeWord s u then 1 else 0:=by
 unfold sew
 rw [sum_comm]
 apply sum_congr rfl
 intro p hp
 simp_rw [colored_match]
 classical
 rw [Finset.sum_eq_single (f∘p)]
 · simp
 · intro g hg hne;simp [Ne.symm hne]
 · simp

lemma sum_sew_complex(f:Fin n→κ)(s t:TraceType n)(u v:Coloring N n):
 (∑g:Fin n→κ,(sew (colored f t v) (colored g s u):ℂ))=(symCount (edgeWord t v) (edgeWord s u):ℂ):=by
 rw [←Nat.cast_sum,sum_sew_flavors]
 unfold symCount
 push_cast
 apply sum_congr rfl;intro p hp;split_ifs <;>norm_num

/-- Sum over all outgoing flavor words is exactly the unflavored
measured color correlator. This holds for any length and any
two permutations, prior to selecting their single-cycle traces. -/
theorem measured_flavor_sum(f:Fin n→κ)(s t:TraceType n):
 (∑g:Fin n→κ,Gaussian.inner (flavoredTrace (N:=N) g s) (flavoredTrace f t))=
 Gaussian.inner (literalTrace (N:=N) s) (literalTrace t):=by
 simp_rw [actual_flavored_pair]
 rw [sum_comm]
 have E(u:Coloring N n):
   (∑g:Fin n→κ,∑v:Coloring N n,(sew (colored f t v) (colored g s u):ℂ))=
   ∑v:Coloring N n,(symCount (edgeWord t v) (edgeWord s u):ℂ):=by
  rw [sum_comm]
  apply sum_congr rfl;intro v hv;exact sum_sew_complex f s t u v
 simp_rw [E]
 rw [AdS5CFT4.Protected.MeasuredWick.measured_trace_pair]
 unfold sewnPair traceFeature
 simp [Complex.ofReal_sum]

lemma sew_balanced_only(f g:Fin n→κ)(s t:TraceType n)(u v:Coloring N n)(h:bag f≠bag g):
 sew (colored f t v) (colored g s u)=0:=by
 unfold sew
 apply sum_eq_zero;intro p hp
 by_cases E:colored f t v∘p=colored g s u
 · have H: f∘p=g:=(colored_match f g s t u v p).mp E |>.1
   have K:bag f=bag g:=by rw [←H,bag_permute]
   exact False.elim (h K)
 · simp [E]

theorem wrong_flavor_zero(f g:Fin n→κ)(s t:TraceType n)(h:bag f≠bag g):
 Gaussian.inner (flavoredTrace (N:=N) g s) (flavoredTrace f t)=0:=by
 rw [actual_flavored_pair]
 simp_rw [sew_balanced_only _ _ _ _ _ _ h,Nat.cast_zero]
 simp

#print axioms actual_flavored_pair
#print axioms measured_flavor_sum
#print axioms wrong_flavor_zero
end AdS5CFT4.Protected.FlavorWick
