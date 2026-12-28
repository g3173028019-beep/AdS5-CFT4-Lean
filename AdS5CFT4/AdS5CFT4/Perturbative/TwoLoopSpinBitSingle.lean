import AdS5CFT4.Perturbative.TwoLoopSpinBitEvaluation

/-! # The actual length-six (three X, three Z) two-loop trace block

Single cycles A,B,C,D and the two selected double cycles E,F:
B,C are reversed cyclic words. The finite sums retain each occurrence
of each marked triple, even if it gives an identical trace packet.
-/
namespace AdS5CFT4.Perturbative.TwoLoopSpinBit
open TraceCut
def A : Word := [false,false,false,true,true,true]
def B : Word := [false,false,true,false,true,true]
def C : Word := [false,false,true,true,false,true]
def D : Word := [false,true,false,true,false,true]
def eWord : Word := [false,false,true,true,false,true]
def fWord : Word := [false,true,false,true,false,true]

def aP : Packet := [A]
def bP : Packet := [B]
def cP : Packet := [C]
def dP : Packet := [D]
def eP : Packet := [[false,true],[false,false,true,true]]
def fP : Packet := [[false,true],[false,true,false,true]]

def term (r : Nat) (p : Packet) (c : ℤ) : Term := ((r,p),c)

def aTerms : List Term :=
  [term 0 aP 8,term 0 bP (-12),term 0 cP (-12),term 0 dP 16,
   term 1 eP (-16),term 1 fP 16,term 2 aP (-8),term 2 bP 4,term 2 cP 4]

def bTerms : List Term :=
  [term 1 fP 8,term 1 eP (-8),term 2 bP (-24),term 2 dP 8,term 2 cP 12,term 2 aP 4]

def cTerms : List Term :=
  [term 1 eP (-8),term 1 fP 8,term 2 aP 4,term 2 bP 12,term 2 cP (-24),term 2 dP 8]

def dTerms : List Term :=
  [term 0 dP (-48),term 0 bP 36,term 0 cP 36,term 0 aP (-24),
   term 1 fP (-96),term 1 eP 96,term 2 bP 24,term 2 cP 24,term 2 dP (-48)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem actual_a_terms : (measuredTerms A singleTrace).Perm aTerms := by decide

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem certified_action (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S)
    (s : Word) (g : Links) (ts : List Term) (cert : (measuredTerms s g).Perm ts) :
    evalSum φ n (rawTerms s g)=evalSum φ n ts := by
  rw [raw_to_measured φ H]
  exact (cert.map (evalTerm φ n)).sum_eq

theorem actual_a_action (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S) :
    evalSum φ n (rawTerms A singleTrace) =
      n^2*(-8*evalPacket φ aP+4*evalPacket φ bP+4*evalPacket φ cP)
      +n*(-16*evalPacket φ eP+16*evalPacket φ fP)
      +(8*evalPacket φ aP-12*evalPacket φ bP-12*evalPacket φ cP+16*evalPacket φ dP) := by
  rw [certified_action φ H n _ _ _ actual_a_terms]
  simp [aTerms,evalSum,evalTerm,evalKey,term]
  ring

end AdS5CFT4.Perturbative.TwoLoopSpinBit

#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_a_action
