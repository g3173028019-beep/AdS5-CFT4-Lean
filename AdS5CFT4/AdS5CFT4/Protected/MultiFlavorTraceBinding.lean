import AdS5CFT4.Protected.MultiFlavorTraceOrbit
import AdS5CFT4.Protected.FlavorSewnTrace
/-! The new loop formula and stable orbit packet refer to the
same literal previously measured flavoredTrace polynomial,
not a parallel model of trace contractions. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS5CFT4.Protected.ColorLoops
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

theorem previous_literal(f:Fin n→F)(s:TraceType n):
 trace (N:=N) f s=FlavorWick.flavoredTrace (N:=N) f s:=by
 unfold trace FlavorWick.flavoredTrace
 simp only [literal_monomial]
 rfl

theorem original_loop_gram(f:Fin n→F)(s t:TraceType n):
 Gaussian.inner (FlavorWick.flavoredTrace (N:=N) f s) (FlavorWick.flavoredTrace f t)=
 ∑p:TraceType n,if f∘p=f then (N:ℂ)^(cycles (loopPerm s t p)) else 0:=by
 rw [←previous_literal,←previous_literal,all_flavor_gram]

#print axioms previous_literal
#print axioms original_loop_gram
end AdS5CFT4.Protected.MultiFlavorTrace
