import AdS5CFT4.SUSY.ClassicalSYMReduction
/-! Independent actual variable-velocity covariant transport
identity for the finite-colour connection and six adjoint scalar
fields. The derivative of a variable gauge parameter is not
silently discarded. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open AdS5CFT4.Gauge

variable {R:Type*}[CommRing R]{N:ℕ}
lemma entryD_smul_variable(p:Chart R)(μ:Space)(r:R)(X:Colour N R):
 entryD p μ (r • X)=r • entryD p μ X+p.partialD μ r • X:=by
 ext i j
 simp [entryD_apply,Matrix.smul_apply,smul_eq_mul,p.leibniz,add_comm]
lemma slotD_smul_variable(p:Chart R)(i:Label)(r:R)(X:Colour N R):
 slotD p i (r • X)=r • slotD p i X+baseD p i r • X:=by
 cases i with
 | inl μ => exact entryD_smul_variable p μ r X
 | inr a => simp [slotD,baseD]
lemma coupled_smul_variable(p:Chart R)(C:Bosons N R)(i:Label)(r:R)(X:Colour N R):
 coupled p C i (r • X)=r • coupled p C i X+baseD p i r • X:=by
 unfold coupled bracket
 rw [slotD_smul_variable,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub]
 abel

theorem variable_transport(p:Chart R)(C:Bosons N R)(v:Label→R)(i:Label):
 (∑j:Label,v j • tensor p C j i)=
 translation p C v i+(∑j:Label,baseD p i (v j) • C j)-
 coupled p C i (gaugeParameter C v):=by
 have H(j:Label):tensor p C j i=slotD p j (C i)-coupled p C i (C j):=by
  unfold tensor coupled bracket;abel
 simp_rw [H,smul_sub,Finset.sum_sub_distrib]
 unfold translation gaugeParameter
 rw [coupled_sum]
 simp_rw [coupled_smul_variable,Finset.sum_add_distrib]
 rw [Fintype.sum_sum_type (f:=fun j:Label=>v j • slotD p j (C i))]
 simp only [slotD,Sum.elim_inl,Sum.elim_inr,AddMonoidHom.zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
 abel
#print axioms variable_transport
end AdS5CFT4.SUSY.ClassicalSYM
