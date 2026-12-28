import AdS5CFT4.Protected.MultiFlavorTraceCenterSet
/-! The actual center correction lies in the span of trace graphs with
a singleton slot. The proof uses the measured color-cut identity for
each separate flavor, including any starting trace that has a singleton. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical
variable {F:Type*}[Fintype F]{N:ℕ}

def hasSingleton(s:TraceType (N+1)):Prop:=∃i,s i=i
def singletonMask(N:ℕ):(TraceType (N+1)→ℂ)→ₗ[ℂ](TraceType (N+1)→ℂ) where
 toFun c s:=if hasSingleton s then c s else 0
 map_add' c d:=by funext s;by_cases H:hasSingleton s <;>simp [H]
 map_smul' a c:=by funext s;by_cases H:hasSingleton s <;>simp [H]

def fixedSpan(f:Fin (N+1)→F):Submodule ℂ (P F N):=
 LinearMap.range ((packetMap f).comp (singletonMask N))

theorem trace_fixed_mem(f:Fin (N+1)→F)(s:TraceType (N+1))(H:hasSingleton s):
 trace (N:=N) f s∈fixedSpan f:=by
 use (fun t=>if t=s then 1 else 0)
 change (∑t:TraceType (N+1),C (if hasSingleton t then (if t=s then 1 else 0) else 0)*trace f t)=_
 rw [sum_eq_single s]
 · simp [H]
 · intro t _ E;simp [E]
 · simp

theorem centerOne_difference(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f)(a:F)(s:TraceType (N+1)):
 centerOne N a (trace f s)-trace f s∈fixedSpan f:=by
 by_cases A:∃i:Fin (N+1),f i=a
 · obtain ⟨i,rfl⟩:=A
   rw [center_one_relation hN f I i s]
   by_cases H:s i=i
   · simp only [H,ite_true,zero_sub]
     exact (fixedSpan f).neg_mem (trace_fixed_mem f s ⟨i,H⟩)
   · rw [if_neg H]
     have M:trace f (cutPerm i s)∈fixedSpan f:=trace_fixed_mem f _ ⟨i,cut_fixed i s⟩
     have R:trace (N:=N) f s-C ((N:ℂ)⁻¹)*trace f (cutPerm i s)-trace f s=
        -((N:ℂ)⁻¹)•trace f (cutPerm i s):=by rw [smul_eq_C_mul,map_neg];ring
     rw [R]
     exact (fixedSpan f).smul_mem _ M
 · rw [center_absent f a (fun i E=>A ⟨i,E⟩),sub_self]
   exact (fixedSpan f).zero_mem

theorem stable_fixed(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f)(a:F)(x:P F N)
 (H:x∈fixedSpan f):centerOne N a x∈fixedSpan f:=by
 obtain ⟨c,rfl⟩:=H
 change centerOne N a (∑s:TraceType (N+1),C (if hasSingleton s then c s else 0)*trace f s)∈fixedSpan f
 rw [map_sum]
 apply Submodule.sum_mem
 intro s _
 by_cases HS:hasSingleton s
 · rw [if_pos HS,map_mul]
   have E:centerOne N a (C (c s))=C (c s):=by simp [centerOne]
   rw [E,←smul_eq_C_mul]
   apply (fixedSpan f).smul_mem
   have D:=centerOne_difference hN f I a s
   have T:=trace_fixed_mem f s HS
   simpa only [sub_add_cancel] using (fixedSpan f).add_mem D T
 · simp [HS]

theorem centered_trace_difference(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f)(s:TraceType (N+1)):
 centeredTrace f s-trace f s∈fixedSpan f:=by
 have K(A:Finset F):centerSet N A (trace f s)-trace f s∈fixedSpan f:=by
   induction A using Finset.induction_on with
   | empty=>rw [center_empty,AlgHom.id_apply,sub_self];exact (fixedSpan f).zero_mem
   | insert a A h ih=>
     rw [center_insert A a h,AlgHom.comp_apply]
     have E:centerOne N a (centerSet N A (trace f s))-trace f s=
       centerOne N a (centerSet N A (trace f s)-trace f s)+
       (centerOne N a (trace f s)-trace f s):=by rw [map_sub];ring
     rw [E]
     exact (fixedSpan f).add_mem (stable_fixed hN f I a _ ih) (centerOne_difference hN f I a s)
 have E:=K univ
 rw [center_all] at E
 exact E

theorem centered_packet_difference(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f)
 (c:TraceType (N+1)→ℂ):
 centerMap N (packetMap f c)-packetMap f c∈fixedSpan f:=by
 change centerMap N (∑s:TraceType (N+1),C (c s)*trace f s)-
    (∑s:TraceType (N+1),C (c s)*trace f s)∈fixedSpan f
 simp only [map_sum,map_mul,←sum_sub_distrib]
 have S(s:TraceType (N+1)):centerMap (F:=F) N (C (c s))=C (c s):=by simp [centerMap]
 simp only [S,←mul_sub]
 apply Submodule.sum_mem
 intro s _
 rw [←smul_eq_C_mul]
 exact (fixedSpan f).smul_mem _ (centered_trace_difference hN f I s)

#print axioms centered_packet_difference
end AdS5CFT4.Protected.MultiFlavorTrace
