import AdS5CFT4.SUSY.RieszClusterMetricTransport
/-! Actual finite measured supersymmetric packet: Q and its Hermitian
radial adjoint define the selected BPS gap H={Q,Q†}. The identification
with a particular PSU(2,2|4) root anticommutator is a representation input.
These are consequences of literal nilpotence, measured adjoint and positive
Gram, not assigned BPS-spectrum formulas. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def gapDirac(Q:Mat J):Mat J:=Q+star Q

def BPSGap(Q:Mat J):Mat J:=star Q*Q+Q*star Q

lemma gapDirac_adj(Q:Mat J):star (gapDirac Q)=gapDirac Q:=by simp [gapDirac,add_comm]

lemma gap_dirac_square(Q:Mat J)(N:Q*Q=0):gapDirac Q*gapDirac Q=BPSGap Q:=by
  have S:star Q*star Q=0:=by
    have E:=congrArg star N
    simpa only [star_mul,star_zero] using E
  unfold gapDirac BPSGap
  rw [add_mul,mul_add,mul_add,N,S,zero_add,add_zero,add_comm]

lemma actual_gap_hermitian(Q:Mat J):(BPSGap Q).IsHermitian:=by
  change star (BPSGap Q)=BPSGap Q
  simp [BPSGap,star_mul]

lemma actual_Q_commutes_gap(Q:Mat J)(N:Q*Q=0):Q*BPSGap Q=BPSGap Q*Q:=by
  unfold BPSGap
  calc
    _=Q*star Q*Q+(Q*Q)*star Q:=by noncomm_ring
    _=Q*star Q*Q:=by rw [N,zero_mul,add_zero]
    _=star Q*(Q*Q)+Q*star Q*Q:=by rw [N,mul_zero,zero_add]
    _=_:=by noncomm_ring

lemma actual_D_commutes_gap(Q:Mat J)(N:Q*Q=0):gapDirac Q*BPSGap Q=BPSGap Q*gapDirac Q:=by
  rw [←gap_dirac_square Q N,Matrix.mul_assoc]

lemma actual_gap_norm(Q:Mat J)(v:J→ℂ):
    packetRead v (BPSGap Q) v=
      ((∑i,Complex.normSq ((Q*ᵥv) i):ℝ):ℂ)+((∑i,Complex.normSq ((star Q*ᵥv) i):ℝ):ℂ):=by
  rw [←measured_frame_gram Q v,←measured_frame_gram (star Q) v,star_star]
  simp only [BPSGap,packetRead,add_mulVec,dotProduct_add]

lemma actual_gap_null(Q:Mat J)(v:J→ℂ):
    BPSGap Q*ᵥv=0 ↔ Q*ᵥv=0 ∧ star Q*ᵥv=0:=by
  constructor
  · intro H
    have E:=actual_gap_norm Q v
    have Z:packetRead v (BPSGap Q) v=0:=by simp [packetRead,H]
    rw [Z,←Complex.ofReal_add] at E
    norm_cast at E
    have A:0≤∑i,Complex.normSq ((Q*ᵥv) i):=Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
    have B:0≤∑i,Complex.normSq ((star Q*ᵥv) i):=Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
    constructor <;> funext i
    · have F:Complex.normSq ((Q*ᵥv) i)≤∑j,Complex.normSq ((Q*ᵥv) j):=
        Finset.single_le_sum (fun _ _=>Complex.normSq_nonneg _) (Finset.mem_univ i)
      have G:Complex.normSq ((Q*ᵥv) i)=0:=by linarith [Complex.normSq_nonneg ((Q*ᵥv) i)]
      exact Complex.normSq_eq_zero.mp G
    · have F:Complex.normSq ((star Q*ᵥv) i)≤∑j,Complex.normSq ((star Q*ᵥv) j):=
        Finset.single_le_sum (fun _ _=>Complex.normSq_nonneg _) (Finset.mem_univ i)
      have G:Complex.normSq ((star Q*ᵥv) i)=0:=by linarith [Complex.normSq_nonneg ((star Q*ᵥv) i)]
      exact Complex.normSq_eq_zero.mp G
  · rintro ⟨A,B⟩
    rw [BPSGap,add_mulVec,←mulVec_mulVec,←mulVec_mulVec,A,B,mulVec_zero,mulVec_zero,add_zero]

lemma gap_null_matrix(Q P:Mat J)(Z:BPSGap Q*P=0):Q*P=0 ∧ star Q*P=0:=by
  have E(j:J):BPSGap Q*ᵥ(fun i=>P i j)=0:=by
    funext i
    exact congrFun (congrFun Z i) j
  constructor <;> ext i j
  · exact congrFun ((actual_gap_null Q _).mp (E j)).1 i
  · exact congrFun ((actual_gap_null Q _).mp (E j)).2 i

theorem actual_gapDirac_null(Q P:Mat J)(Z:BPSGap Q*P=0):gapDirac Q*P=0:=by
  obtain ⟨A,B⟩:=gap_null_matrix Q P Z
  rw [gapDirac,add_mul,A,B,add_zero]

#print axioms gap_dirac_square
#print axioms actual_Q_commutes_gap
#print axioms actual_gap_norm
#print axioms actual_gap_null
#print axioms actual_gapDirac_null
end AdS5CFT4.SUSY.Riesz
