import AdS5CFT4.SUSY.SU2TwoLoopProjectedSew
import AdS5CFT4.SUSY.SU2TwoLoopPairColor
/-! General three-mark BKS color kernel when all marked fields
lie on three distinct cyclic traces, or the two commutator
derivatives p,q lie together. Each differentiated color unit
is fused against the actual arbitrary spectator block by
matrix-unit completeness and the tracefree commutator read.
No restriction on the length of spectator blocks. -/
noncomputable section
open Matrix Finset BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
def packetCore {N:ℕ}(C B P Q T:Mat N R):R:=
  trace (br C T*br (br P Q) B)
lemma packet_p {N:ℕ}(C B P Q T:Mat N R):
    packetCore C B P Q T=trace (P*br Q (br B (br C T))):=by
  unfold packetCore
  rw [Matrix.trace_mul_comm (br C T) _,trace_br_first,trace_br_first]
lemma packet_q {N:ℕ}(C B P Q T:Mat N R):
    packetCore C B P Q T=trace (Q*br (br B (br C T)) P):=by
  unfold packetCore
  rw [Matrix.trace_mul_comm (br C T) _,trace_br_first,trace_br_sew]
lemma packet_r {N:ℕ}(C B P Q T:Mat N R):
    packetCore C B P Q T=trace (T*br (br (br P Q) B) C):=by
  unfold packetCore
  rw [trace_br_sew]

lemma fuse_p_gap {N:ℕ}(α:R)(C B Q T X:Mat N R):
    (∑p:Ix N,packetCore C B (E (d p)) Q T*trace (PE α p*X))=
      packetCore C B X Q T:=by
  simp_rw [packet_p]
  have H:=pe_selector α (br Q (br B (br C T))) (trace_br_zero _ _) (jRead X 1)
  have E:(∑p:Ix N,trace (E (d p)*br Q (br B (br C T)))*trace (PE α p*X))=
      ∑p:Ix N,trace (E (d p)*br Q (br B (br C T)))*trace (E p*X):=by
    simpa [jRead,smul_eq_mul] using H
  rw [E,fusion,Matrix.trace_mul_comm]
lemma fuse_q_gap {N:ℕ}(α:R)(C B P T X:Mat N R):
    (∑q:Ix N,packetCore C B P (E (d q)) T*trace (PE α q*X))=
      packetCore C B P X T:=by
  simp_rw [packet_q]
  have H:=pe_selector α (br (br B (br C T)) P) (trace_br_zero _ _) (jRead X 1)
  have E:(∑q:Ix N,trace (E (d q)*br (br B (br C T)) P)*trace (PE α q*X))=
      ∑q:Ix N,trace (E (d q)*br (br B (br C T)) P)*trace (E q*X):=by
    simpa [jRead,smul_eq_mul] using H
  rw [E,fusion,Matrix.trace_mul_comm]
lemma fuse_r_gap {N:ℕ}(α:R)(C B P Q X:Mat N R):
    (∑r:Ix N,packetCore C B P Q (E (d r))*trace (PE α r*X))=
      packetCore C B P Q X:=by
  simp_rw [packet_r]
  have H:=pe_selector α (br (br (br P Q) B) C) (trace_br_zero _ _) (jRead X 1)
  have E:(∑r:Ix N,trace (E (d r)*br (br (br P Q) B) C)*trace (PE α r*X))=
      ∑r:Ix N,trace (E (d r)*br (br (br P Q) B) C)*trace (E r*X):=by
    simpa [jRead,smul_eq_mul] using H
  rw [E,fusion,Matrix.trace_mul_comm]

theorem three_distinct_trace_sew {N:ℕ}(α:R)(C B X Y Z:Mat N R):
    (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*
      (trace (PE α p*X)*trace (PE α q*Y)*trace (PE α r*Z)))=
      packetCore C B X Y Z:=by
  have Hr(p q:Ix N):
      (∑r:Ix N,core C B p q r*(trace (PE α p*X)*trace (PE α q*Y)*trace (PE α r*Z)))=
      trace (PE α p*X)*trace (PE α q*Y)*packetCore C B (E (d p)) (E (d q)) Z :=by
    simp only [core]
    change _=_
    have T(r:Ix N):trace (br C (E (d r))*br (br (E (d p)) (E (d q))) B)*
        (trace (PE α p*X)*trace (PE α q*Y)*trace (PE α r*Z))=
      trace (PE α p*X)*trace (PE α q*Y)*
        (packetCore C B (E (d p)) (E (d q)) (E (d r))*trace (PE α r*Z)):=by
      unfold packetCore;ring
    simp_rw [T,←mul_sum,fuse_r_gap]
  simp_rw [Hr]
  have F(p:Ix N):(∑q:Ix N,trace (PE α p*X)*trace (PE α q*Y)*
      packetCore C B (E (d p)) (E (d q)) Z)=
      trace (PE α p*X)*packetCore C B (E (d p)) Y Z:=by
    simp_rw [show ∀q:Ix N,trace (PE α p*X)*trace (PE α q*Y)*
      packetCore C B (E (d p)) (E (d q)) Z=
      trace (PE α p*X)*(packetCore C B (E (d p)) (E (d q)) Z*trace (PE α q*Y)) by intro q;ring]
    rw [←mul_sum,fuse_q_gap]
  simp_rw [F,mul_comm (trace (PE α _*X)) (packetCore _ _ _ _ _)]
  rw [fuse_p_gap]

theorem pair_pq_trace_sew {N:ℕ}(α:R)(C B X Y Z:Mat N R):
    (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*
      (trace (PE α p*X*PE α q*Y)*trace (PE α r*Z)))=
      trace (br B (br C Z)*X)*trace Y-trace X*trace (Y*br B (br C Z)):=by
  have E(p q:Ix N):
      (∑r:Ix N,core C B p q r*(trace (PE α p*X*PE α q*Y)*trace (PE α r*Z)))=
        kappa (br B (br C Z)) p q*trace (PE α p*X*PE α q*Y):=by
    have T(r:Ix N):core C B p q r*(trace (PE α p*X*PE α q*Y)*trace (PE α r*Z))=
      (packetCore C B (E (d p)) (E (d q)) (E (d r))*trace (PE α r*Z))*trace (PE α p*X*PE α q*Y):=by
      unfold core packetCore;ring
    simp_rw [T,←sum_mul,fuse_r_gap]
    congr 1
    rw [packet_p,kappa_p]
  simp_rw [E,pair_sew]

#print axioms three_distinct_trace_sew
#print axioms pair_pq_trace_sew
end AdS5CFT4.SUSY.SU2TwoLoop
