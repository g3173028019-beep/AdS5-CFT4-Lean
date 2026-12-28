import AdS5CFT4.Protected.MultiFlavorTraceCollisionMarker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! At the first unstable rank n=N+1 and distinct flavor labels,
the actual trace-span kernel is exactly the sign line. Transpositions
generate all permutations, and each sign flip was forced by a
literal monomial coefficient of the original color polynomials. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open MvPolynomial Finset
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical
variable {F:Type*}[Fintype F]{N:ℕ}

theorem unique_signed_relation(f:Fin (N+1)→F)(I:Function.Injective f)
 (c:TraceType (N+1)→ℂ)(Z:(∑s:TraceType (N+1),C (c s)*trace (N:=N) f s)=0):
 ∀s,c s=signC s*c 1:=by
 intro s
 induction s using Equiv.Perm.swap_induction_on with
 | one=>simp [signC]
 | swap_mul t a b h ih=>
   rw [actual_relation_pair f I c Z a b h t,ih,swap_sign a b h];ring

theorem literal_kernel_iff(f:Fin (N+1)→F)(I:Function.Injective f)(c:TraceType (N+1)→ℂ):
 (∑s:TraceType (N+1),C (c s)*trace (N:=N) f s)=0↔
 ∃k:ℂ,∀s,c s=k*signC s:=by
 constructor
 · intro H
   exact ⟨c 1,fun s=>by rw [unique_signed_relation f I c H s,mul_comm]⟩
 · rintro ⟨k,H⟩
   simp_rw [H,map_mul,mul_assoc,←mul_sum]
   rw [actual_fundamental_trace_identity (by omega :N<N+1) f,mul_zero]

def packetMap(f:Fin (N+1)→F):(TraceType (N+1)→ℂ)→ₗ[ℂ]P F N where
 toFun c:=∑s:TraceType (N+1),C (c s)*trace (N:=N) f s
 map_add' c d:=by simp [Pi.add_apply,map_add,add_mul,sum_add_distrib]
 map_smul' k c:=by simp [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul,mul_assoc,mul_sum]

theorem actual_kernel_line(f:Fin (N+1)→F)(I:Function.Injective f):
 LinearMap.ker (packetMap f)=Submodule.span ℂ ({signC}:Set (TraceType (N+1)→ℂ)):=by
 ext c
 rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
 change (∑s:TraceType (N+1),C (c s)*trace (N:=N) f s)=0↔∃k:ℂ,k•signC=c
 rw [literal_kernel_iff f I]
 constructor
 · rintro ⟨k,h⟩
   exact ⟨k,funext (fun i=>(h i).symm)⟩
 · rintro ⟨k,h⟩
   exact ⟨k,fun i=>(congrFun h i).symm⟩

lemma sign_nonzero:(signC:TraceType (N+1)→ℂ)≠0:=by
 intro Z
 have E:=congrFun Z 1
 simp [signC] at E

theorem actual_nullity_one(f:Fin (N+1)→F)(I:Function.Injective f):
 Module.finrank ℂ (LinearMap.ker (packetMap f))=1:=by
 rw [actual_kernel_line f I,finrank_span_singleton sign_nonzero]

theorem actual_trace_rank(f:Fin (N+1)→F)(I:Function.Injective f):
 Module.finrank ℂ (LinearMap.range (packetMap f))=(N+1).factorial-1:=by
 have K:Module.finrank ℂ (LinearMap.range (packetMap f))+
     Module.finrank ℂ (LinearMap.ker (packetMap f))=Module.finrank ℂ (TraceType (N+1)→ℂ):=
   LinearMap.finrank_range_add_finrank_ker _
 rw [actual_nullity_one f I] at K
 simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_perm,Fintype.card_fin] using congrArg (fun v:ℕ=>v-1) K

theorem measured_radical_line(f:Fin (N+1)→F)(I:Function.Injective f)(c:TraceType (N+1)→ℂ):
 Gaussian.inner (packetMap f c) (packetMap f c)=0↔
 ∃k:ℂ,∀s,c s=k*signC s:=by
 rw [←literal_kernel_iff f I]
 change Gaussian.inner (packetMap f c) (packetMap f c)=0↔packetMap f c=0
 constructor
 · intro H
   by_contra Z
   have P:=Gaussian.self_pos (packetMap f c) Z
   rw [H] at P
   norm_num at P
 · intro H;rw [H];simp [Gaussian.inner_coeff]

#print axioms literal_kernel_iff
#print axioms actual_kernel_line
#print axioms actual_nullity_one
#print axioms actual_trace_rank
#print axioms measured_radical_line
end AdS5CFT4.Protected.MultiFlavorTrace
