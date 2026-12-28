import AdS5CFT4.Perturbative.TwoLoopSpinBitSingle

namespace AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem actual_b_terms : (measuredTerms B singleTrace).Perm bTerms := by decide

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem actual_b_action (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S) :
    evalSum φ n (rawTerms B singleTrace) =
      n^2*(4*evalPacket φ aP-24*evalPacket φ bP+12*evalPacket φ cP+8*evalPacket φ dP)
      +n*(-8*evalPacket φ eP+8*evalPacket φ fP) := by
  rw [certified_action φ H n _ _ _ actual_b_terms]
  simp [bTerms,evalSum,evalTerm,evalKey,term]
  ring

end AdS5CFT4.Perturbative.TwoLoopSpinBit
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_b_action
