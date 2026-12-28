import AdS5CFT4.Protected.MultiFlavorTraceCenterCut
/-! Centering each flavor successively is the actual simultaneous
orthogonal trace subtraction. Flavor-disjoint maps commute because
the retained trace polynomial of a flavor contains only its own variables. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def centerSet(N:ℕ)(A:Finset F):P F N→ₐ[ℂ]P F N:=
 aeval (fun e:Label F N=>X e-if e.1∈A∧e.2.1=e.2.2 then
    C ((N:ℂ)⁻¹)*∑i:Fin N,X (e.1,(i,i)) else 0)

theorem center_empty:
 centerSet (F:=F) N ∅=AlgHom.id ℂ (P F N):=by
 ext e;simp [centerSet]
theorem center_all:
 centerSet N (univ:Finset F)=centerMap N:=by
 ext e;simp [centerSet,centerMap]
theorem center_insert(A:Finset F)(a:F)(h:a∉A):
 centerSet N (insert a A)=(centerOne N a).comp (centerSet N A):=by
 ext e
 simp only [centerSet,aeval_X,AlgHom.comp_apply,mem_insert]
 by_cases E:e.1=a
 · have H:e.1∉A:=by simpa [E] using h
   simp [E,H,h,centerOne]
 · by_cases B:e.1∈A
   · by_cases D:e.2.1=e.2.2
     · simp [E,B,D,centerOne]
     · simp [E,B,D,centerOne]
   · simp [E,B,centerOne]

theorem center_absent(f:Fin n→F)(a:F)(H:∀i,f i≠a)(s:TraceType n):
 centerOne N a (trace (N:=N) f s)=trace f s:=by
 unfold trace word
 simp only [map_sum,map_prod]
 apply sum_congr rfl
 intro u _
 apply prod_congr rfl
 intro i _
 simp [centerOne,edge,H i]

#print axioms center_insert
#print axioms center_absent
end AdS5CFT4.Protected.MultiFlavorTrace
