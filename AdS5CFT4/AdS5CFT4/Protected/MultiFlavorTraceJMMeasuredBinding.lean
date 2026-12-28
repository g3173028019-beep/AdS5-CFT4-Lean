import AdS5CFT4.Protected.MultiFlavorTraceJMGram
import AdS5CFT4.Protected.FlavorSewnTrace
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*} [Fintype F] {n:ℕ}
theorem actual_measured_marked(N:ℕ)(f:Fin n→F)(s t:P n):
 Gaussian.inner (FlavorWick.flavoredTrace (N:=N) f s) (FlavorWick.flavoredTrace f t)=(marked N f s t:ℂ):=by
 rw [FlavorWick.actual_flavored_pair]
 unfold marked FlavorWick.sew
 simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
 conv_lhs=>enter [2,u];rw [Finset.sum_comm]
 rw [Finset.sum_comm]
 rfl
def tracePacket(N:ℕ)(f:Fin n→F)(v:P n→ℂ):MvPolynomial (F×(Fin N×Fin N)) ℂ:=∑t:P n,C (v t)*FlavorWick.flavoredTrace (N:=N) f t
theorem actual_measured_packet_column(N:ℕ)(f:Fin n→F)(v:P n→ℂ)(s:P n):
 Gaussian.inner (FlavorWick.flavoredTrace (N:=N) f s) (tracePacket N f v)=∑t:P n,(marked N f s t:ℂ)*v t:=by
 unfold tracePacket
 simp only [inner_sum_right,inner_scalarR,actual_measured_marked]
 apply sum_congr rfl;intro t _;ring
lemma actual_measured_packet_G(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(v:P n→ℂ)(s:P n):
 Gaussian.inner (FlavorWick.flavoredTrace (N:=N) f s) (tracePacket N f v)=G N v s:=by
 rw [actual_measured_packet_column]
 exact actual_G N f I v s (fun s t=>(marked N f s t:ℂ)) (fun _ _=>rfl)
/-- The radical of the actual JM color convolution is precisely the literal Gaussian trace relation. -/
theorem actual_physical_radical(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(v:P n→ℂ):
 (∀s:P n,G N v s=0)↔tracePacket N f v=0:=by
 constructor
 · intro H
   have row(s:P n):Gaussian.inner (FlavorWick.flavoredTrace (N:=N) f s) (tracePacket N f v)=0:=by rw [actual_measured_packet_G N f I v s,H]
   have Z:Gaussian.inner (tracePacket N f v) (tracePacket N f v)=0:=by
    conv_lhs=>arg 1;rw [tracePacket]
    simp only [inner_sum_left,inner_scalarL,row,mul_zero,sum_const_zero]
   by_contra E
   have Pos:=Gaussian.self_pos _ E
   rw [Z] at Pos;norm_num at Pos
 · intro H s
   rw [←actual_measured_packet_G N f I v s,H]
   simp [Gaussian.inner_coeff]
#print axioms actual_measured_marked
#print axioms actual_physical_radical
end AdS5CFT4.Protected.MultiFlavorJM
