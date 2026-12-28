import AdS5CFT4.Perturbative.TwoLoopSpinBitSingle

/-! # Reverse mixing from a genuine double trace

The incoming links (0123)(45) encode Tr(X²Z²) Tr(XZ), not a
formal auxiliary spin state. Both two-loop color reconnections
are applied to its two original cycles, and the result includes
four actual single-trace terms at order 1/N.
-/
namespace AdS5CFT4.Perturbative.TwoLoopSpinBit

def eTerms : List Term :=
  [term 2 eP (-16),term 2 fP 16,
   term 1 aP 24,term 1 bP (-20),term 1 cP (-20),term 1 dP 16]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem actual_e_terms : (measuredTerms eWord doubleTrace).Perm eTerms := by decide

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem actual_e_action (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S) :
    evalSum φ n (rawTerms eWord doubleTrace) =
      n^2*(-16*evalPacket φ eP+16*evalPacket φ fP)
      +n*(24*evalPacket φ aP-20*evalPacket φ bP-20*evalPacket φ cP+16*evalPacket φ dP) := by
  rw [certified_action φ H n _ _ _ actual_e_terms]
  simp [eTerms,evalSum,evalTerm,evalKey,term]
  ring

end AdS5CFT4.Perturbative.TwoLoopSpinBit
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_e_action
