import AdS5CFT4.SUSY.SU2TwoLoopGeneralThreeFusion
/-! Remaining true two-trace BKS three-mark color contraction:
p,r (or q,r) lie on one cyclic trace with arbitrary two
spectator gaps, and the remaining derivative lies on a
second cyclic trace. Three adjoint actions produce eight
actual double-trace terms after the last matrix-unit sandwich. -/
noncomputable section
open Matrix Finset BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
lemma sandwich_gap_trace {N:ℕ}(U V X Y:Mat N R):
    (∑r:Ix N,trace (U*E (d r)*V*X*E r*Y))=trace (V*X)*trace (Y*U):=by
  have E(r:Ix N):U*E (d r)*V*X*E r*Y=U*(E (d r)*(V*X)*E r)*Y:=by
    simp [mul_assoc]
  simp_rw [E]
  rw [←Matrix.trace_sum,←sum_mul,←mul_sum,sandwich]
  simp only [mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm U Y]

def joinEight {N:ℕ}(A B C X Y:Mat N R):R:=
  trace X*trace (Y*A*B*C)-trace (C*X)*trace (Y*A*B)-
    trace (B*X)*trace (Y*A*C)+trace (C*B*X)*trace (Y*A)-
    trace (A*X)*trace (Y*B*C)+trace (C*A*X)*trace (Y*B)+
    trace (B*A*X)*trace (Y*C)-trace (C*B*A*X)*trace Y

theorem adjoint_gap_eight {N:ℕ}(A B C X Y:Mat N R):
    (∑r:Ix N,trace (br A (br B (br C (E (d r))))*X*E r*Y))=
      joinEight A B C X Y:=by
  have E(r:Ix N):br A (br B (br C (E (d r))))*X*E r*Y =
     (A*B*C*E (d r)*1*X*E r*Y)-
     (A*B*E (d r)*C*X*E r*Y)-
     (A*C*E (d r)*B*X*E r*Y)+
     (A*E (d r)*(C*B)*X*E r*Y)-
     (B*C*E (d r)*A*X*E r*Y)+
     (B*E (d r)*(C*A)*X*E r*Y)+
     (C*E (d r)*(B*A)*X*E r*Y)-
     (1*E (d r)*(C*B*A)*X*E r*Y):=by
    unfold br;noncomm_ring
  simp_rw [E]
  simp only [Matrix.trace_add,Matrix.trace_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    sandwich_gap_trace]
  simp only [Matrix.one_mul,Matrix.mul_one,joinEight,mul_assoc]

def markedPair {N:ℕ}(X Y Z:Mat N R)(P Q T:Mat N R):R:=
  trace (P*X*T*Y)*trace (Q*Z)
lemma pair_proj {N:ℕ}(α:R)(C B X Y Z:Mat N R):
    (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*markedPair X Y Z (PE α p) (PE α q) (PE α r))=
      ∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*markedPair X Y Z (E p) (E q) (E r):=by
  apply drop_three
  · intro Q T
    refine ⟨jRead (X*T*Y) (trace (Q*Z)),?_⟩
    intro P;simp [jRead,markedPair,mul_assoc,mul_comm]
  · intro P T
    refine ⟨jRead Z (trace (P*X*T*Y)),?_⟩
    intro Q;simp [jRead,markedPair]
  · intro P Q
    refine ⟨(trace (Q*Z)) • gapLinear (P*X) Y,?_⟩
    intro T
    rw [LinearMap.smul_apply,gapLinear_apply]
    simp [smul_eq_mul,markedPair,mul_comm]

theorem pair_pr_trace_sew {N:ℕ}(α:R)(C B X Y Z:Mat N R):
    (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*markedPair X Y Z (PE α p) (PE α q) (PE α r))=
      joinEight Z B C X Y:=by
  rw [pair_proj]
  have Q(p r:Ix N):
      (∑q:Ix N,core C B p q r*markedPair X Y Z (E p) (E q) (E r))=
        packetCore C B (E (d p)) Z (E (d r))*trace (E p*X*E r*Y):=by
    have E0(q:Ix N):core C B p q r*markedPair X Y Z (E p) (E q) (E r)=
      (packetCore C B (E (d p)) (E (d q)) (E (d r))*trace (E q*Z))*trace (E p*X*E r*Y):=by
      unfold packetCore core markedPair;ring
    simp_rw [E0,←sum_mul]
    have F:=fuse_q_gap (0:R) C B (E (d p)) (E (d r)) Z
    simpa [PE] using congrArg (fun z=>z*trace (E p*X*E r*Y)) F
  have S(p:Ix N):
      (∑q:Ix N,∑r:Ix N,core C B p q r*markedPair X Y Z (E p) (E q) (E r))=
        ∑r:Ix N,packetCore C B (E (d p)) Z (E (d r))*trace (E p*X*E r*Y):=by
    rw [sum_comm]
    simp_rw [Q]
  simp_rw [S]
  rw [sum_comm]
  have U(r:Ix N):
      (∑p:Ix N,packetCore C B (E (d p)) Z (E (d r))*trace (E p*X*E r*Y))=
      packetCore C B (X*E r*Y) Z (E (d r)):=by
    have F:=fuse_p_gap (0:R) C B Z (E (d r)) (X*E r*Y)
    simpa [PE,mul_assoc] using F
  simp_rw [U,packet_p]
  have T(r:Ix N):trace ((X*E r*Y)*br Z (br B (br C (E (d r)))))=
      trace (br Z (br B (br C (E (d r))))*X*E r*Y):=by
    rw [Matrix.trace_mul_comm]
    simp [mul_assoc]
  simp_rw [T]
  exact adjoint_gap_eight Z B C X Y

theorem pair_qr_trace_sew {N:ℕ}(α:R)(C B X Y Z:Mat N R):
    (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*markedPair X Y Z (PE α q) (PE α p) (PE α r))=
      -joinEight Z B C X Y:=by
  rw [sum_comm]
  have E(q p r:Ix N):core C B p q r*markedPair X Y Z (PE α q) (PE α p) (PE α r)=
    -(core C B q p r*markedPair X Y Z (PE α q) (PE α p) (PE α r)):=by rw [core_swap,neg_mul]
  simp_rw [E,Finset.sum_neg_distrib,pair_pr_trace_sew]

#print axioms adjoint_gap_eight
#print axioms pair_pr_trace_sew
#print axioms pair_qr_trace_sew
end AdS5CFT4.SUSY.SU2TwoLoop
