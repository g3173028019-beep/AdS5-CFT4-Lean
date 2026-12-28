import AdS5CFT4.Protected.FiniteColorCenterMarkedSource
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F]{N n:ℕ}
def literalTraceSynthesis(N:ℕ)(f:Fin n→F):(P n→ℂ)→ₗ[ℂ]PolyF F N where
 toFun:=literalPacket N f
 map_add' v w:=by simp [literalPacket,Pi.add_apply,map_add,add_mul,sum_add_distrib]
 map_smul' c v:=by
   unfold literalPacket;rw [smul_sum];apply sum_congr rfl;intro s _
   simp [Pi.smul_apply,MvPolynomial.smul_eq_C_mul,mul_assoc]
abbrev literalTraceSpan(N:ℕ)(f:Fin n→F):Submodule ℂ (PolyF F N):=(literalTraceSynthesis N f).range
lemma actual_literal_trace_mem(N:ℕ)(f:Fin n→F)(s:P n):traceLiteral (N:=N) f s∈literalTraceSpan N f:=by
 refine ⟨fun t=>if t=s then 1 else 0,?_⟩
 change literalPacket N f (fun t=>if t=s then 1 else 0)=_
 unfold literalPacket
 rw [sum_eq_single s]
 · simp
 · intro t _ h;simp [h]
 · simp
lemma actual_center_one_span(hN:0<N)(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(x:PolyF F N)(X:x∈literalTraceSpan N f):
 literalCenterSet N {f a} x∈literalTraceSpan N f:=by
 obtain ⟨v,V⟩:=X
 change literalPacket N f v=x at V
 rw [←V];unfold literalPacket;rw [map_sum]
 apply Submodule.sum_mem;intro s _
 rw [map_mul]
 have C0:literalCenterSet N {f a} (C (v s))=C (v s):=by simp [literalCenterSet]
 rw [C0,←MvPolynomial.smul_eq_C_mul]
 apply (literalTraceSpan N f).smul_mem
 rw [actual_literal_center_one hN f I a s]
 by_cases H:s a=a
 · rw [if_pos H];exact (literalTraceSpan N f).zero_mem
 · rw [if_neg H,←MvPolynomial.smul_eq_C_mul]
   exact (literalTraceSpan N f).sub_mem (actual_literal_trace_mem N f s) ((literalTraceSpan N f).smul_mem _ (actual_literal_trace_mem N f (centerCutPerm a s)))
theorem actual_center_distinct_span(hN:0<N)(A:Finset (Fin n))(x:PolyF (Fin n) N)(X:x∈literalTraceSpan N (id:Fin n→Fin n)):
 literalCenterSet N A x∈literalTraceSpan N (id:Fin n→Fin n):=by
 letI : DecidableEq (Fin n) := Classical.decEq _
 induction A using Finset.induction_on with
 |empty=>rw [literal_center_empty,AlgHom.id_apply];exact X
 |insert a A h ih=>
   rw [literal_center_insert (N:=N) A a h,AlgHom.comp_apply]
   exact actual_center_one_span hN (id:Fin n→Fin n) Function.injective_id a _ ih
#print axioms actual_literal_trace_mem
#print axioms actual_center_distinct_span
end AdS5CFT4.Protected.MultiFlavorJM
