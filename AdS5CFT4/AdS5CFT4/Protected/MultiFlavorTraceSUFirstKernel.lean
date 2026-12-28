import AdS5CFT4.Protected.MultiFlavorTraceCenterTriangle
import Mathlib.Logic.Equiv.Fin.Rotate
/-! The first unstable-rank traceless relation is also unique after
singleton traces are removed. This is a separate proof: a relation
between centered derangement traces lifts to an actual U(N) relation
plus a packet supported only on singleton graphs. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical
variable {F:Type*}[Fintype F]{N:ℕ}

def derangedSign(s:TraceType (N+1)):ℂ:=if hasSingleton s then 0 else signC s

theorem centered_read(f:Fin (N+1)→F)(c:TraceType (N+1)→ℂ):
 centerMap N (packetMap f c)=∑s:TraceType (N+1),C (c s)*centeredTrace (N:=N) f s:=by
 change centerMap N (∑s:TraceType (N+1),C (c s)*trace f s)=_
 simp [centeredTrace,centerMap]

theorem centered_first_kernel_iff(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f)
 (c:TraceType (N+1)→ℂ)(C0:∀s,hasSingleton s→c s=0):
 centerMap N (packetMap f c)=0↔∃k:ℂ,∀s,c s=k*derangedSign s:=by
 constructor
 · intro Z
   have E:=centered_packet_difference hN f I c
   rw [Z,zero_sub] at E
   have A:packetMap f c∈fixedSpan f:=by simpa using (fixedSpan f).neg_mem E
   obtain ⟨d,D⟩:=A
   have D':packetMap f (singletonMask N d)=packetMap f c:=D
   have K:packetMap f (c-singletonMask N d)=0:=by rw [map_sub,D',sub_self]
   rcases (literal_kernel_iff f I (c-singletonMask N d)).mp K with ⟨k,h⟩
   refine ⟨k,fun s=>?_⟩
   by_cases HS:hasSingleton s
   · simp [C0 s HS,derangedSign,HS]
   · simpa [derangedSign,singletonMask,HS] using h s
 · rintro ⟨k,H⟩
   rw [centered_read]
   have E:(∑s:TraceType (N+1),C (c s)*centeredTrace (N:=N) f s)=
     C k*∑s:TraceType (N+1),C (signC s)*centeredTrace f s:=by
     rw [mul_sum]
     apply sum_congr rfl;intro s _
     by_cases HS:hasSingleton s
     · obtain ⟨i,A⟩:=HS
       rw [singleton_zero hN.ne' f s i A,mul_zero,mul_zero,mul_zero]
     · rw [H s,derangedSign,if_neg HS,map_mul,mul_assoc]
   rw [E,centered_fundamental_trace_identity (by omega :N<N+1) f,mul_zero]

lemma deranged_sign_ne_zero(hN:0<N):(derangedSign:TraceType (N+1)→ℂ)≠0:=by
 have H:¬hasSingleton (finRotate (N+1)):=by
   rintro ⟨i,E⟩
   by_cases A:i=Fin.last N
   · subst i
     rw [finRotate_last] at E
     have K:=congrArg Fin.val E
     simp at K;omega
   · have K:=congrArg Fin.val E
     rw [coe_finRotate_of_ne_last A] at K
     omega
 intro Z
 have E:=congrFun Z (finRotate (N+1))
 have K:signC (finRotate (N+1))=0:=by simpa [derangedSign,H] using E
 have M:((Equiv.Perm.sign (finRotate (N+1)):ℤˣ):ℤ)≠0:=Units.ne_zero _
 unfold signC at K
 exact M (by exact_mod_cast K)

def centeredPacket(f:Fin (N+1)→F):(TraceType (N+1)→ℂ)→ₗ[ℂ]P F N:=
 (centerMap N).toLinearMap.comp (packetMap f)

theorem centered_first_kernel_line(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f):
 LinearMap.ker (centeredPacket f) ⊓ LinearMap.ker (singletonMask N)=
 Submodule.span ℂ ({derangedSign}:Set (TraceType (N+1)→ℂ)):=by
 ext c
 rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,Submodule.mem_span_singleton]
 change (centerMap N (packetMap f c)=0∧singletonMask N c=0)↔∃a:ℂ,a•derangedSign=c
 constructor
 · rintro ⟨H,E⟩
   have C0(s:TraceType (N+1))(A:hasSingleton s):c s=0:=by
     have K:=congrFun E s
     simpa [singletonMask,A] using K
   rcases (centered_first_kernel_iff hN f I c C0).mp H with ⟨k,h⟩
   exact ⟨k,funext (fun s=>(h s).symm)⟩
 · rintro ⟨k,h⟩
   have S(s:TraceType (N+1)):c s=k*derangedSign s:=(congrFun h s).symm
   have C0(s:TraceType (N+1))(A:hasSingleton s):c s=0:=by simp [S s,derangedSign,A]
   refine ⟨(centered_first_kernel_iff hN f I c C0).mpr ⟨k,S⟩,?_⟩
   funext s
   by_cases A:hasSingleton s <;>simp [singletonMask,A,C0]

theorem centered_first_nullity_one(hN:0<N)(f:Fin (N+1)→F)(I:Function.Injective f):
 Module.finrank ℂ (↥(LinearMap.ker (centeredPacket f) ⊓ LinearMap.ker (singletonMask N)))=1:=by
 rw [centered_first_kernel_line hN f I,finrank_span_singleton (deranged_sign_ne_zero hN)]

#print axioms centered_first_kernel_iff
#print axioms centered_first_kernel_line
#print axioms centered_first_nullity_one
end AdS5CFT4.Protected.MultiFlavorTrace
