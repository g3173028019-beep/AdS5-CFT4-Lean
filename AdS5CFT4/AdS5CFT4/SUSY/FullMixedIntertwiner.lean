import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NoncommRing
/-! A finite two-site intertwiner theorem in any genuine
associative operator algebra. This is the reusable
normal-ordering comparison, separate from the concrete
mixed Fock realization and the physical angular density.
Both creator and dual-annihilator graded actions are needed;
an even pair density then commutes with the generator
whenever its two-site matrix intertwines the pair action. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed.Intertwiner
open BigOperators
variable {I R:Type*}[Fintype I][Ring R][Algebra ℂ R]
def vertex(h:I→I→ℂ)(P D:I→R):R:=∑u:I,∑v:I,h u v • (P u*D v)
lemma local_word(Q:R)(P D:I→R)(T:I→I→ℂ)(sg:I→ℂ)
 (C:∀u,Q*P u-sg u • (P u*Q)=∑x:I,T x u • P x)
 (A:∀v,Q*D v-sg v • (D v*Q)= -(sg v • ∑y:I,T v y • D y))
 (u v:I)(H:sg u*sg v=1):
 Q*(P u*D v)-(P u*D v)*Q=
 (∑x:I,T x u • P x)*D v-P u*(∑y:I,T v y • D y):=by
 have C':Q*P u=(∑x:I,T x u • P x)+sg u • (P u*Q):=eq_add_of_sub_eq (C u)
 have A':Q*D v= -(sg v • ∑y:I,T v y • D y)+sg v • (D v*Q):=eq_add_of_sub_eq (A v)
 calc
  _=(Q*P u)*D v-(P u*D v)*Q:=by rw [mul_assoc Q]
  _=(∑x:I,T x u • P x)*D v+sg u • (P u*(Q*D v))-(P u*D v)*Q:=by
   rw [C',add_mul,smul_mul_assoc,mul_assoc (P u)]
  _=_:=by
   rw [A']
   simp only [mul_add,mul_neg,mul_smul_comm,smul_add,smul_neg,smul_smul,H,one_smul,←mul_assoc (P u)]
   abel
lemma sew_left(h T:I→I→ℂ)(F:I→I→R):
 (∑u:I,∑v:I,h u v • (∑x:I,T x u • F x v))=
 ∑x:I,∑v:I,(∑u:I,T x u*h u v) • F x v:=by
 simp only [Finset.smul_sum,smul_smul]
 calc
  _=∑u:I,∑x:I,∑v:I,(h u v*T x u) • F x v:=by
   apply Finset.sum_congr rfl;intro u _;exact Finset.sum_comm
  _=∑x:I,∑u:I,∑v:I,(h u v*T x u) • F x v:=Finset.sum_comm
  _=∑x:I,∑v:I,∑u:I,(h u v*T x u) • F x v:=by
   apply Finset.sum_congr rfl;intro x _;exact Finset.sum_comm
  _=_:=by
   apply Finset.sum_congr rfl;intro x _
   apply Finset.sum_congr rfl;intro v _
   rw [Finset.sum_smul]
   apply Finset.sum_congr rfl;intro u _
   rw [mul_comm]
lemma sew_right(h T:I→I→ℂ)(F:I→I→R):
 (∑u:I,∑v:I,h u v • (∑y:I,T v y • F u y))=
 ∑u:I,∑y:I,(∑v:I,h u v*T v y) • F u y:=by
 simp only [Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl;intro u _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro y _
 rw [Finset.sum_smul]
theorem true_intertwiner(Q:R)(P D:I→R)(h T:I→I→ℂ)(sg:I→ℂ)
 (C:∀u,Q*P u-sg u • (P u*Q)=∑x:I,T x u • P x)
 (A:∀v,Q*D v-sg v • (D v*Q)= -(sg v • ∑y:I,T v y • D y))
 (even:∀u v,h u v≠0→sg u*sg v=1)
 (pair:∀a b,(∑x:I,T a x*h x b)=∑x:I,h a x*T x b):
 Q*vertex h P D=vertex h P D*Q:=by
 have W(u v:I):h u v • (Q*(P u*D v)-(P u*D v)*Q)=
  h u v • (∑x:I,T x u • (P x*D v))-h u v • (∑y:I,T v y • (P u*D y)):=by
  by_cases H:h u v=0
  · simp [H]
  · rw [local_word Q P D T sg C A u v (even u v H),Finset.sum_mul,Finset.mul_sum]
    simp only [smul_sub,smul_mul_assoc,mul_smul_comm]
 have E:Q*vertex h P D-vertex h P D*Q=0:=by
  unfold vertex
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,←Finset.sum_sub_distrib,←smul_sub]
  simp_rw [W]
  simp only [Finset.sum_sub_distrib]
  rw [sew_left h T (fun x v=>P x*D v),sew_right h T (fun x v=>P x*D v)]
  simp_rw [pair]
  rw [sub_self]
 exact sub_eq_zero.mp E
#print axioms true_intertwiner
end AdS5CFT4.SUSY.FullMixed.Intertwiner
