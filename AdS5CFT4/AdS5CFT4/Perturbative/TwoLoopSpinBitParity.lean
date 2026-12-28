import AdS5CFT4.Perturbative.TwoLoopSpinBitB

namespace AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem actual_c_terms : (measuredTerms C singleTrace).Perm cTerms := by decide

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem actual_c_action (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S) :
    evalSum φ n (rawTerms C singleTrace) =
      n^2*(4*evalPacket φ aP+12*evalPacket φ bP-24*evalPacket φ cP+8*evalPacket φ dP)
      +n*(-8*evalPacket φ eP+8*evalPacket φ fP) := by
  rw [certified_action φ H n _ _ _ actual_c_terms]
  simp [cTerms,evalSum,evalTerm,evalKey,term]
  ring

/-- The odd parity single-trace combination has exactly cancelling
    finite-color split/join corrections, not just a planar eigenvalue. -/
theorem actual_odd_parity (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S) :
    evalSum φ n (rawTerms B singleTrace)-evalSum φ n (rawTerms C singleTrace)=
      (-36)*n^2*(evalPacket φ bP-evalPacket φ cP) := by
  rw [actual_b_action φ H,actual_c_action φ H]
  ring

end AdS5CFT4.Perturbative.TwoLoopSpinBit
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_odd_parity
