import AdS5CFT4.Protected.HolomorphicCutVertex
noncomputable section
namespace AdS5CFT4.Protected.HoloTrace
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly H Hmap Pair)
open scoped Classical BigOperators
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
lemma grad_single(f g:F):grad f (obs [g]:Poly F ι)=if g=f then 1 else 0:=by
 rw [grad_obs];by_cases h:g=f <;> simp [rootCuts,h,word]
lemma H_singleton(f:F):H (obs [f]:Poly F ι)=0:=by
 rw [actual_H_single];apply Finset.sum_eq_zero;intro p _
 have hp:p.val.1≠p.val.2:=ne_of_lt p.property
 by_cases a:f=p.val.1 <;> by_cases b:f=p.val.2 <;> simp [channel,rootCuts,a,b,hp,Ne.symm hp]
lemma cross_singleton(P:Poly F ι)(f:F):crossH P (obs [f])=0:=by
 unfold crossH;apply Finset.sum_eq_zero;intro p _
 simp only [crossD,grad_single]
 by_cases a:f=p.val.1 <;> by_cases b:f=p.val.2 <;>
   simp [a,b] <;> try abel
lemma actual_trace_factor(P:Poly F ι)(f:F):H (P*obs [f])=obs [f]*H P:=by
 rw [actual_H_product,H_singleton,cross_singleton,mul_zero,add_zero,add_zero]
def traceIdeal:Ideal (Poly F ι):=Ideal.span (Set.range fun f:F=>obs [f])
lemma trace_mem(f:F):(obs [f]:Poly F ι)∈traceIdeal:=Ideal.subset_span ⟨f,rfl⟩
theorem actual_preserved(P:Poly F ι)(h:P∈traceIdeal):H P∈traceIdeal:=by
 obtain ⟨c,hc⟩:∃c:F→Poly F ι,∑f:F,c f*(obs [f]:Poly F ι)=P:=by
   simpa [traceIdeal,smul_eq_mul] using Ideal.mem_span_range_iff_exists_fun.mp h
 rw [←hc]
 change Hmap (∑f:F,c f*obs [f])∈traceIdeal
 rw [map_sum]
 apply Ideal.sum_mem;intro f _
 change H (c f*obs [f])∈traceIdeal
 rw [actual_trace_factor,mul_comm]
 exact Ideal.mul_mem_left _ _ (trace_mem f)
lemma quotient_congr(P S:Poly F ι)(h:Ideal.Quotient.mk traceIdeal P=Ideal.Quotient.mk traceIdeal S):
 Ideal.Quotient.mk traceIdeal (H P)=Ideal.Quotient.mk traceIdeal (H S):=by
 apply Ideal.Quotient.eq.mpr
 change Hmap P-Hmap S∈traceIdeal
 rw [←map_sub]
 exact actual_preserved _ (Ideal.Quotient.eq.mp h)
def reducedH(q:Poly F ι ⧸ traceIdeal):Poly F ι ⧸ traceIdeal:=Ideal.Quotient.mk traceIdeal (H (Classical.choose (Ideal.Quotient.mk_surjective q)))
theorem actual_reducedH(P:Poly F ι):reducedH (Ideal.Quotient.mk traceIdeal P)=Ideal.Quotient.mk traceIdeal (H P):=quotient_congr _ _ (Classical.choose_spec (Ideal.Quotient.mk_surjective _))
#print axioms actual_reducedH
end AdS5CFT4.Protected.HoloTrace
