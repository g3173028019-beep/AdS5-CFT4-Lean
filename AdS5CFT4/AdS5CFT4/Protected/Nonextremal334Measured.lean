import AdS5CFT4.Protected.Nonextremal334Cycles

/-! Actual N² per flavor Gaussian integral of the two cyclic
nonextremal triple-trace charts. Every color assignment and every
matching is summed. Exact adjacent chart N⁴+3N² and alternating
chart 4N²; the full labeled polarization coefficient multiplies
the independent 3×3 and 4+2 cyclic placements. -/
noncomputable section
namespace AdS5CFT4.Protected.Nonextremal334
open Finset MeasureTheory
open AdS5CFT4.Protected.FlavorWick (sew actual_sewing actual_L1)
open AdS5CFT4.Protected.ColorLoops (consistent cycles coloring_count)
open scoped Classical ComplexConjugate

lemma sew_four{N:ℕ}(alt:Bool)(u:Color N):
 sew (holo u) (anti alt u)=∑bc:Bool×Bool,if consistent (loop alt (pairPerm bc.1 bc.2)) u then 1 else 0:=by
 calc
  sew (holo u) (anti alt u) = (∑p:Equiv.Perm (Fin 5),if flavor∘p=flavor then (if holo u∘p=anti alt u then 1 else 0) else 0) := by
    unfold sew
    apply sum_congr rfl
    intro p hp
    by_cases hm:holo u∘p=anti alt u
    · simp [hm,sewing_flavor alt u p hm]
    · simp [hm]
  _=(∑p:{p:Equiv.Perm (Fin 5)//flavor∘p=flavor},if holo u∘p.val=anti alt u then 1 else 0):=by
    rw [←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ]
  _=_:=by
    rw [←Equiv.sum_comp validEquiv]
    apply sum_congr rfl;intro bc hbc
    change (if holo u∘pairPerm bc.1 bc.2=anti alt u then 1 else 0)=_
    simp only [actual_match_iff alt u _ (pair_preserves _ _)]

def chartDensity{N:ℕ}(alt:Bool)(u:Color N)(X:Label N→ℂ):ℂ:=
 conj (∏i:Fin 5,X (anti alt u i))*(∏i:Fin 5,X (holo u i))
def chart(N:ℕ)(alt:Bool):ℂ:=
 ∫X,∑u:Color N,chartDensity alt u X ∂Gaussian.ensemble (Label N)

theorem chart_absolute_L1(N:ℕ)(alt:Bool):
 Integrable (fun X=>∑u:Color N,chartDensity alt u X) (Gaussian.ensemble (Label N)):=by
 exact integrable_finsetSum _ (fun u _=>actual_L1 (holo u) (anti alt u))

theorem actual_chart(N:ℕ)(alt:Bool):
 chart N alt=∑bc:Bool×Bool,(N:ℂ)^(faceCount alt bc.1 bc.2):=by
 unfold chart chartDensity
 rw [integral_finsetSum _ (fun u _=>actual_L1 (holo u) (anti alt u))]
 simp_rw [actual_sewing,sew_four,Nat.cast_sum]
 rw [sum_comm]
 apply sum_congr rfl;intro bc hbc
 have E(u:Color N):((if consistent (loop alt (pairPerm bc.1 bc.2)) u then (1:ℕ) else 0):ℂ)=
   if consistent (loop alt (pairPerm bc.1 bc.2)) u then 1 else 0:=by split_ifs <;>norm_num
 have H:=coloring_count N (loop alt (pairPerm bc.1 bc.2))
 have G:=congrArg (fun n:ℕ=>(n:ℂ)) H
 push_cast at G
 rw [actual_cycles] at G
 convert G using 1 <;> try simp

theorem adjacent_chart(N:ℕ):chart N false=(N:ℂ)^4+3*(N:ℂ)^2:=by
 rw [actual_chart,Fintype.sum_prod_type]
 simp [Fintype.sum_bool,faceCount]
 ring

theorem alternating_chart(N:ℕ):chart N true=4*(N:ℂ)^2:=by
 rw [actual_chart,Fintype.sum_prod_type]
 simp [Fintype.sum_bool,faceCount]
 ring

def coefficient(N:ℕ):ℂ:=9*(4*chart N false+2*chart N true)
theorem exact_coefficient(N:ℕ):coefficient N=36*(N:ℂ)^4+180*(N:ℂ)^2:=by
 unfold coefficient
 rw [adjacent_chart,alternating_chart]
 ring

#print axioms chart_absolute_L1
#print axioms actual_chart
#print axioms exact_coefficient
end AdS5CFT4.Protected.Nonextremal334
