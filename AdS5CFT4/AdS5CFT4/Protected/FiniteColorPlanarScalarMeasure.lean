import AdS5CFT4.Protected.FiniteColorPlanarBosonOrder
import AdS5CFT4.Protected.MultiFlavorRepeatedMeasuredBinding
import AdS5CFT4.Protected.MultiFlavorRepeatedOrbitGram
import AdS5CFT4.SUSY.FullMixedWickColorLoops
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators
lemma scalar_prefix_weight {K n:ℕ}(a:Label K 0)(b:Fin n→Label K 0)(i:Fin n):prefixWeight a b i=1:=by simp [prefixWeight,scalar_koszul_one]
theorem actual_scalar_route_weight {K:ℕ}(n:ℕ)(a b:Fin n→Label K 0)(p:Equiv.Perm (Fin n)):routeWeight n a b p=1:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   obtain ⟨⟨i,q⟩,H⟩:=(routeEquiv n).surjective p
   rw [←H]
   change routeWeight (n+1) a b (firstRoute i q)=1
   rw [routeWeight_step,scalar_prefix_weight,ih,one_mul]
#print axioms actual_scalar_route_weight
end AdS5CFT4.SUSY.FullMixed
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.SUSY.FullMixed (Label Mix gram permTrace loopCount LoopOrbits loopColoringEquiv actual_graded_trace_gram actual_scalar_route_weight wickLoop gram_sum_left gram_sum_right gram_smul_left gram_smul_right)
open scoped Classical ComplexConjugate BigOperators
variable {K n:ℕ}
lemma actual_loop_same_weight(N:ℕ)(q:P n):W N q=(N:ℂ)^(loopCount q):=by
 unfold W count
 let e:Good N q≃(LoopOrbits q→Fin N):=loopColoringEquiv N q
 rw [Fintype.card_congr e]
 simp [AdS5CFT4.SUSY.FullMixed.loopCount]
theorem actual_scalar_fock_pair(N:ℕ)(a:Fin n→Label K 0)(s t:P n):gram (permTrace (N:=N) a s) (permTrace a t)=Gaussian.inner (traceLiteral (N:=N) a s) (traceLiteral a t):=by
 rw [actual_graded_trace_gram,actual_repeated_literal_gram N a (actual_repeated_Sewasured N a)]
 apply sum_congr rfl;intro p _
 rw [actual_scalar_route_weight,one_mul,wickLoop,actual_loop_same_weight]
 by_cases E:a∘⇑p=a
 · simp only [if_pos E]
 · simp only [if_neg E]
def scalarFockPacket(N:ℕ)(a:Fin n→Label K 0)(v:P n→ℂ):Mix K 0 N:=∑p:P n,v p • permTrace a p
theorem actual_scalar_fock_packet(N:ℕ)(a:Fin n→Label K 0)(v w:P n→ℂ):gram (scalarFockPacket N a v) (scalarFockPacket N a w)=Gaussian.inner (literalPacket N a v) (literalPacket N a w):=by
 unfold scalarFockPacket literalPacket
 rw [gram_sum_left,inner_sum_left]
 apply sum_congr rfl;intro s _
 rw [gram_smul_left,inner_scalarL]
 simp_rw [gram_sum_right,inner_sum_right,gram_smul_right,inner_scalarR,actual_scalar_fock_pair]
 rw [starRingEnd_apply]
#print axioms actual_loop_same_weight
#print axioms actual_scalar_fock_pair
#print axioms actual_scalar_fock_packet
end AdS5CFT4.Protected.MultiFlavorJM
