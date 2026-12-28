import AdS5CFT4.SUSY.StressSpinTwoRead
/-! Pending certificate: the sparse actual read is verified separately.
Ordinary kernel decide on the concrete Finset packet currently does not
normalize its compressions; do not infer the following primary claims
until this certificate is actually accepted. No native_decide. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
lemma k_certificate:compressST (spinTwoPacket.flatMap kTerm)=[]:=by decide +kernel
theorem spin_two_K(i j:Fin 2):doubleOp (K i j) actualSpinTwo=0:=by
 rw [spin_two_actual]
 by_cases h:i=0∧j=0
 · obtain ⟨rfl,rfl⟩:=h
   rw [kCompile_sound,←compressST_sound,k_certificate,eval_nil]
 · induction spinTwoPacket with
   | nil=>simp [eval]
   | cons t l ih=>simp [eval_cons,val,db,map_add,map_smul,evenTwo_read,actual_k_other _ _ _ h,ih]
lemma r_certificate(a b:Fin 4)(h:a≠b):compressST (spinTwoPacket.flatMap (rTerm a b))=[]:=by
 fin_cases a <;>fin_cases b <;>first | contradiction | decide +kernel
theorem spin_two_R_off(a b:Fin 4)(h:a≠b):doubleOp (R a b) actualSpinTwo=0:=by
 rw [spin_two_actual,rCompile_sound a b h,←compressST_sound,r_certificate a b h,eval_nil]
#print axioms spin_two_actual
#print axioms k_certificate
#print axioms r_certificate
#print axioms spin_two_K
#print axioms spin_two_R_off
end AdS5CFT4.SUSY.Singleton.Stress
