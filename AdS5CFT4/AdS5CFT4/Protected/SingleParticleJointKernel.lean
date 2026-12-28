import AdS5CFT4.Protected.MeasuredHomogeneousTraceAdjoint
import AdS5CFT4.Protected.SingleParticleCutoff

/-! Physical finite-rank protected particles are exactly the common
vacua of all lower positive-charge trace annihilators on each
invariant holomorphic sector (single-trace annihilators suffice).
This identifies the full joint kernel, including its disappearance
above rank, and is independent of choosing a trace partition basis. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical
variable {N p:ℕ}

lemma orthMulti_span(F:GramHom N p)(h:orthMulti F)(G:P N)(hG:G∈multiSpan N p):
 Gaussian.inner F.val G=0:=by
 let L:P N→ₗ[ℂ]ℂ:={
  toFun G:=Gaussian.inner F.val G
  map_add' G H:=AdS5CFT4.Perturbative.BargmannTransport.inner_add_right _ _ _
  map_smul' c G:=by simpa [smul_eq_C_mul] using inner_scalarR c F.val G }
 have E:multiSpan N p≤LinearMap.ker L:=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hc,hl,rfl⟩
  exact h ks hp hc hl
 exact E hG

theorem orthMulti_lower(F:GramHom N p)(h:orthMulti F){q:ℕ}(hq:0<q)(hqp:q<p)
 (A:P N)(hA:A∈GramHom N q):
 (measuredLower (p-q) A F.val).val=0:=by
 let D:=measuredLower (p-q) A F.val
 have d:D.val∈GramHom N (p-q):=lower_trace _ A F.val (gram_is_invariant A hA).2 (gram_is_invariant F.val F.property).2
 have M:A*D.val∈multiSpan N p:=by
  have E:=pair_product_multi hq (show 0<p-q by omega) (⟨A,hA⟩:GramHom N q) (⟨D.val,d⟩:GramHom N (p-q))
  rwa [show q+(p-q)=p by omega] at E
 exact (Gaussian.inner_self_zero_iff _).mp ((lower_pair _ _ _ D).trans (orthMulti_span F h _ M))

lemma raw_trace_mem(N q:ℕ)(hq:0<q):tr N q∈GramHom N q:=by
 rw [AdS5CFT4.Protected.TraceSplit.literal_cycle N q hq]
 exact literal_mem_gram N q _

def traceAnnihilatorGround(F:GramHom N p):Prop:=
 ∀q:ℕ,0<q→q<p→(measuredLower (p-q) (tr N q) F.val).val=0

def completeAnnihilatorGround(F:GramHom N p):Prop:=
 ∀q:ℕ,0<q→q<p→∀A:P N,A∈GramHom N q→(measuredLower (p-q) A F.val).val=0

theorem singleTrace_ground_iff(F:GramHom N p):traceAnnihilatorGround F↔orthMulti F:=by
 constructor
 · intro H ks hk hs hl
   cases ks with
   | nil=>simp at hl
   | cons q qs=>
    have hq:0<q:=hk q (by simp)
    have hr:0<qs.sum:=by
     cases qs with
     | nil=>simp at hl
     | cons r ls=>
      have E:0<r:=hk r (by simp)
      simp only [List.sum_cons];omega
    have S:q+qs.sum=p:=by simpa using hs
    have R:qs.sum=p-q:=by omega
    have D:(word N qs).IsHomogeneous (p-q):=R▸word_homogeneous N qs
    let G:PolyGrade N (p-q):=⟨word N qs,D⟩
    rw [word_cons]
    change Gaussian.inner F.val (tr N q*G.val)=0
    rw [←lower_pair,H q hq (by omega)]
    simp [Gaussian.inner_coeff]
 · intro H q hq hqp
   exact orthMulti_lower F H hq hqp _ (raw_trace_mem N q hq)

theorem complete_ground_iff(F:GramHom N p):completeAnnihilatorGround F↔traceAnnihilatorGround F:=by
 constructor
 · intro h q hq hp;exact h q hq hp _ (raw_trace_mem N q hq)
 · intro h q hq hp A A0;exact orthMulti_lower F ((singleTrace_ground_iff F).mp h) hq hp A A0

theorem ground_unique_supported(hN:p≤N)(hp:0<p)(F:GramHom N p):
 traceAnnihilatorGround F↔∃c:ℂ,F=c • inverseGramVector N p:=by
 rw [singleTrace_ground_iff,unique_single_line hN hp]

theorem ground_absent_above_rank(hN:N<p)(F:GramHom N p):
 traceAnnihilatorGround F↔F=0:=by rw [singleTrace_ground_iff,zero_complement_above_rank hN]

#print axioms singleTrace_ground_iff
#print axioms complete_ground_iff
#print axioms ground_unique_supported
#print axioms ground_absent_above_rank
end AdS5CFT4.Protected.SingleParticle
