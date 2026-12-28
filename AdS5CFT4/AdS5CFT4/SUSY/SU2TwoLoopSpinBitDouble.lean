import AdS5CFT4.SUSY.SU2TwoLoopSpinBitRead
import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
/-! Actual independent double trace enumerations of the
same spin-bit source. Terms with one closed color loop
survive and join the two original traces. These are genuine
1/N terms in the normalized operator, not only planar
Konishi data. The equality to the original normal-ordered
operator will use the separate double-trace source proof. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Poly Mat S S_trace)
open AdS5CFT4.Perturbative (Word obs readAt obs_at valueWord Pol)
open AdS5CFT4.Perturbative.TwoLoopSpinBit (Term Packet Links measuredTerms rawTerms evalSum evalPacket evalKey evalTerm certified_action term)
set_option backward.isDefEq.respectTransparency false
def dLinks:Links:=[1,0,3,2]
def termsC:List Term:=[term 1 pa 64,term 1 pb (-64)]
def termsE:List Term:=[term 1 pa (-32),term 1 pb 32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem certC:(measuredTerms wb dLinks).Perm termsC:=by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem certE:(measuredTerms wa dLinks).Perm termsE:=by decide
theorem actual_spinbit_C{N:ℕ}(hN:0<N):evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wb dLinks)=
  64*(N:Poly 2 N)*dif N:=by
 rw [certified_action (readPhysical N) (read_one hN) _ _ _ _ certC]
 simp only [termsC,evalSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,evalTerm,evalKey,term,read_A,read_B]
 norm_num
 unfold dif
 ring
theorem actual_spinbit_E{N:ℕ}(hN:0<N):evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wa dLinks)=
  -32*(N:Poly 2 N)*dif N:=by
 rw [certified_action (readPhysical N) (read_one hN) _ _ _ _ certE]
 simp only [termsE,evalSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,evalTerm,evalKey,term,read_A,read_B]
 norm_num
 unfold dif
 ring
theorem source_spinbit_A{N:ℕ}(hN:0<N):D4 (A4 N)=evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wa cyclic4):=by rw [D4_A hN,actual_spinbit_A hN]
theorem source_spinbit_B{N:ℕ}(hN:0<N):D4 (B4 N)=evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wb cyclic4):=by rw [D4_B hN,actual_spinbit_B hN]
#print axioms actual_spinbit_C
#print axioms actual_spinbit_E
#print axioms source_spinbit_A
#print axioms source_spinbit_B
end AdS5CFT4.SUSY.SU2TwoLoop
