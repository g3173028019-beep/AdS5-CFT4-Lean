import AdS5CFT4.Protected.MultiFlavorTraceJMLiteralGram
import AdS5CFT4.Protected.MultiFlavorTraceJMHookIndependence
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*} [Fintype F] {n:ℕ}
def literalPacket(N:ℕ)(f:Fin n→F)(v:P n→ℂ):PolyF F N:=∑t:P n,C (v t)*traceLiteral f t
theorem actual_literal_packet_G(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(v:P n→ℂ)(s:P n):
 Gaussian.inner (traceLiteral (N:=N) f s) (literalPacket N f v)=G N v s:=by
 unfold literalPacket
 simp only [inner_sum_right,inner_scalarR,actual_literal_marked N f I]
 calc _=∑t:P n,(marked N f s t:ℂ)*v t:=by apply sum_congr rfl;intro t _;ring
      _=_:=actual_G N f I v s (fun s t=>(marked N f s t:ℂ)) (fun _ _=>rfl)
/-- Measured positive Gaussian radical is precisely the literal trace relation. Auxiliary distinct marks, not all fixed-flavor SYM. -/
theorem actual_literal_radical(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(v:P n→ℂ):
 (∀s:P n,G N v s=0)↔literalPacket N f v=0:=by
 constructor
 · intro H
   have row(s:P n):Gaussian.inner (traceLiteral (N:=N) f s) (literalPacket N f v)=0:=by rw [actual_literal_packet_G N f I v s,H]
   have Z:Gaussian.inner (literalPacket N f v) (literalPacket N f v)=0:=by
    conv_lhs=>arg 1;rw [literalPacket]
    simp only [inner_sum_left,inner_scalarL,row,mul_zero,sum_const_zero]
   by_contra E
   have Pos:=Gaussian.self_pos _ E
   rw [Z] at Pos;norm_num at Pos
 · intro H s
   rw [←actual_literal_packet_G N f I v s,H]
   simp [Gaussian.inner_coeff]
/-- At length N+2 all selected sign-hook packets give literal trace identities. -/
theorem actual_signed_hook_relation(N:ℕ)(f:Fin (N+2)→F)(I:Function.Injective f)(a b:Fin (N+2)):
 literalPacket N f (signedHook a b)=0:=(actual_literal_radical N f I _).mp (fun s=>actual_signed_hook_null N a b s)
theorem actual_sign_relation(N:ℕ)(f:Fin (N+2)→F)(I:Function.Injective f):literalPacket N f (fun p=>sgn p)=0:=by
 apply (actual_literal_radical N f I _).mp
 intro s;rw [sign_eigen]
 have E:(∏i∈range (N+2),((N:ℂ)-i))=0:=Finset.prod_eq_zero (mem_range.mpr (by omega:N<N+2)) (by simp)
 rw [E,zero_mul]
#print axioms actual_literal_radical
#print axioms actual_signed_hook_relation
#print axioms actual_sign_relation
end AdS5CFT4.Protected.MultiFlavorJM
