import AdS5CFT4.Protected.TwoFormSourceFirstOrder
/-! Pass from the inverted potential to the original lower-coordinate
bulk source on an open upper-halfspace neighbourhood. This makes
the first-order equation an equation on the actual differentiated
source, not merely equality of pointwise fields. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real Filter VectorExchange MaxwellSource ProcaSource
open scoped Topology
def sourceCurl3(n:ℕ)(C ε:ℝ)(x:V)(a b c:Five):ℝ:=
 dir (fun y=>chiralSource n C ε y b c) x a-dir (fun y=>chiralSource n C ε y a c) x b+
 dir (fun y=>chiralSource n C ε y a b) x c
lemma source_dir(n:ℕ)(C ε:ℝ){x:V}(hz:0<x 0)(a b m:Five):
 dir (fun y=>chiralSource n C ε y a b) x m=dir (fun y=>chiralPulled n C ε y a b) x m:=by
 have P:∀ᶠ t in 𝓝 (0:ℝ),0<seg x m t 0:=(pD x m 0).continuousAt.eventually (by simpa using lt_mem_nhds hz)
 have E:(fun t=>chiralSource n C ε (seg x m t) a b)=ᶠ[𝓝 0] fun t=>chiralPulled n C ε (seg x m t) a b:=
   P.mono (fun _ h=>(actual_chiral_source n C ε h a b).symm)
 exact E.deriv_eq
lemma original_source_curl(n:ℕ)(C ε:ℝ){x:V}(hz:0<x 0)(a b c:Five):
 sourceCurl3 n C ε x a b c=chiralCurl n C ε x a b c:=by
 unfold sourceCurl3 chiralCurl
 rw [source_dir n C ε hz,source_dir n C ε hz,source_dir n C ε hz]
theorem actual_massive_two_form(n:ℕ)(C ε L:ℝ)(hε:ε^2=1){x:V}(hz:0<x 0)(hL:0<L)(k:Fin 10):
 x 0/L*(rowSign k:ℝ)*sourceCurl3 n C ε x (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
 -(ε*(n:ℝ)/L)*chiralSource n C ε x (rowPair k).1 (rowPair k).2:=by
 rw [original_source_curl n C ε hz]
 exact original_first_order n C ε L hε hz hL k
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.actual_massive_two_form
