import AdS5CFT4.SUSY.SU2TwoLoopSpectatorRead
import AdS5CFT4.Perturbative.TwoLoopSpinBitSingle
import AdS5CFT4.Perturbative.QuarticMixing
/-! Independent literal finite-color two-loop spin-bit source
(Bellucci et al. hep-th/0411261 (3.7)) on the two length-four
single traces. All 4³ ordered triples, including coincident
indices and both reconnection loops, are enumerated by the
existing verified physical sum, not by the differential vertex.
The actual packet evaluator is the same SU(N) coordinate ring. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Poly Mat S S_trace T4)
open AdS5CFT4.Perturbative (Word obs readAt obs_at valueWord Pol)
open AdS5CFT4.Perturbative.TwoLoopSpinBit (Term Packet Links measuredTerms rawTerms evalSum evalPacket evalKey evalTerm certified_action term)
set_option backward.isDefEq.respectTransparency false
def cyclic4:Links:=[1,2,3,0]
def wa:Word:=[false,true,false,true]
def wb:Word:=[false,false,true,true]
def pa:Packet:=[wa]
def pb:Packet:=[wb]
def termsA:List Term:=[term 2 pa (-32),term 2 pb 32]
def termsB:List Term:=[term 2 pa 16,term 2 pb (-16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem certA:(measuredTerms wa cyclic4).Perm termsA:=by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000 in
theorem certB:(measuredTerms wb cyclic4).Perm termsB:=by decide
def readPhysical(N:ℕ):Pol (Fin N) (Poly 2 N)→+*Poly 2 N:=readAt P Z
lemma read_one{N:ℕ}(hN:0<N)(b:Bool):readPhysical N (obs [b])=0:=by
 rw [readPhysical,obs_at]
 cases b <;> simp only [valueWord,Bool.false_eq_true,ite_false,ite_true,Matrix.mul_one]
 all_goals exact S_trace hN _
lemma read_A(N:ℕ):evalPacket (readPhysical N) pa=A4 N:=by
 simp only [evalPacket,pa,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,readPhysical,obs_at,wa,valueWord]
 simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.mul_one,A4,T4,P,Z,mul_assoc]
lemma read_B(N:ℕ):evalPacket (readPhysical N) pb=B4 N:=by
 simp only [evalPacket,pb,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,readPhysical,obs_at,wb,valueWord]
 simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.mul_one,B4,T4,P,Z,mul_assoc]
theorem actual_spinbit_A{N:ℕ}(hN:0<N):evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wa cyclic4)=
  -32*(N:Poly 2 N)^2*dif N:=by
 rw [certified_action (readPhysical N) (read_one hN) _ _ _ _ certA]
 simp only [termsA,evalSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,evalTerm,evalKey,term,read_A,read_B]
 norm_num
 unfold dif
 ring
theorem actual_spinbit_B{N:ℕ}(hN:0<N):evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wb cyclic4)=
  16*(N:Poly 2 N)^2*dif N:=by
 rw [certified_action (readPhysical N) (read_one hN) _ _ _ _ certB]
 simp only [termsB,evalSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,evalTerm,evalKey,term,read_A,read_B]
 norm_num
 unfold dif
 ring
#print axioms actual_spinbit_A
#print axioms actual_spinbit_B
end AdS5CFT4.SUSY.SU2TwoLoop
