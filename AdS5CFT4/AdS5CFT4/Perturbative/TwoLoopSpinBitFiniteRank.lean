import AdS5CFT4.Perturbative.TwoLoopSpinBitParity
import AdS5CFT4.Perturbative.QuarticMixing

/-! # Rank-two actual trace relations and a nonzero finite-color witness

At SU(2) the selected six-field trace words are not independent.
Check the original trace identities on arbitrary traceless 2×2
matrices, then independently check the two-loop routing formula
respects those very relations. This is not a claim of faithfulness of
a formal six-dimensional trace span at small rank.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.TwoLoopSpinBit
open Matrix
open scoped BigOperators
abbrev M2 := Mat (Fin 2) ℂ

theorem eval_absence_singletons (X Z : M2) (hx : X.trace=0) (hz : Z.trace=0) :
    ∀ f : Bool,readAt X Z (obs [f])=0 := by
  intro f
  cases f <;> simp [obs_at,valueWord,hx,hz]

theorem actual_rank2_relations (X Z : M2) (hx : X.trace=0) (hz : Z.trace=0) :
    evalPacket (readAt X Z) aP=evalPacket (readAt X Z) bP ∧
    evalPacket (readAt X Z) aP=evalPacket (readAt X Z) cP ∧
    evalPacket (readAt X Z) eP-evalPacket (readAt X Z) fP=
      evalPacket (readAt X Z) aP-evalPacket (readAt X Z) dP := by
  have X1 : X 1 1= -X 0 0 := by
    simp [Matrix.trace,Fin.sum_univ_two] at hx
    linear_combination hx
  have Z1 : Z 1 1= -Z 0 0 := by
    simp [Matrix.trace,Fin.sum_univ_two] at hz
    linear_combination hz
  constructor
  · simp [evalPacket,aP,bP,A,B,obs_at,valueWord,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,X1,Z1]
    all_goals ring
  · constructor
    · simp [evalPacket,aP,cP,A,C,obs_at,valueWord,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,X1,Z1]
      all_goals ring
    · simp [evalPacket,aP,dP,eP,fP,A,D,obs_at,valueWord,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,X1,Z1]
      all_goals ring

theorem actual_rank2_AB_compatible (X Z : M2) (hx : X.trace=0) (hz : Z.trace=0) :
    evalSum (readAt X Z) 2 (rawTerms A singleTrace)=
      evalSum (readAt X Z) 2 (rawTerms B singleTrace) := by
  obtain ⟨hAB,hAC,hEF⟩:=actual_rank2_relations X Z hx hz
  have H:=eval_absence_singletons X Z hx hz
  rw [actual_a_action (readAt X Z) H,actual_b_action (readAt X Z) H]
  rw [←hAB,←hAC]
  linear_combination -16*hEF

theorem actual_rank2_A_reduced (X Z : M2) (hx : X.trace=0) (hz : Z.trace=0) :
    evalSum (readAt X Z) 2 (rawTerms A singleTrace)/4=
      (-12)*(evalPacket (readAt X Z) aP-evalPacket (readAt X Z) dP) := by
  obtain ⟨hAB,hAC,hEF⟩:=actual_rank2_relations X Z hx hz
  have H:=eval_absence_singletons X Z hx hz
  rw [actual_a_action (readAt X Z) H,←hAB,←hAC]
  linear_combination -8*hEF

theorem actual_rank2_BC_compatible (X Z : M2) (hx : X.trace=0) (hz : Z.trace=0) :
    evalSum (readAt X Z) 2 (rawTerms B singleTrace)=
      evalSum (readAt X Z) 2 (rawTerms C singleTrace) := by
  obtain ⟨hAB,hAC,hEF⟩:=actual_rank2_relations X Z hx hz
  have H:=eval_absence_singletons X Z hx hz
  have E:=actual_odd_parity (readAt X Z) H (2:ℂ)
  rw [←hAB,←hAC,sub_self,mul_zero] at E
  exact sub_eq_zero.mp E

def probeX : M2 := !![1,0;0,-1]
def probeZ : M2 := !![1,1;1,-1]

theorem probe_traces : probeX.trace=0 ∧ probeZ.trace=0 := by
  norm_num [probeX,probeZ,Matrix.trace,Fin.sum_univ_two]

theorem probe_values :
    evalPacket (readAt probeX probeZ) aP=4 ∧ evalPacket (readAt probeX probeZ) bP=4 ∧
    evalPacket (readAt probeX probeZ) cP=4 ∧ evalPacket (readAt probeX probeZ) dP=(-4) ∧
    evalPacket (readAt probeX probeZ) eP=8 ∧ evalPacket (readAt probeX probeZ) fP=0 := by
  norm_num [evalPacket,aP,bP,cP,dP,eP,fP,A,B,C,D,obs_at,valueWord,
    probeX,probeZ,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]

/-- This is an actual trace-polynomial value of the full finite-rank
    two-loop operator, while its planar A contribution vanishes on
    this particular traceless pair. The nonplanar contribution
    is therefore not just a formal trace-routing coefficient. -/
theorem actual_rank2_nonplanar_witness :
    evalSum (readAt probeX probeZ) 2 (rawTerms A singleTrace)/4=(-96) := by
  obtain ⟨hA,hB,hC,hD,hE,hF⟩:=probe_values
  rw [actual_a_action (readAt probeX probeZ) (eval_absence_singletons _ _ probe_traces.1 probe_traces.2),
    hA,hB,hC,hD,hE,hF]
  norm_num

def oddX : Mat (Fin 3) ℂ := !![1,0,0;0,0,0;0,0,-1]
def oddZ : Mat (Fin 3) ℂ := !![0,1,0;0,0,1;1,0,0]

theorem odd_probe_traceless : ∀ f : Bool,readAt oddX oddZ (obs [f])=0 := by
  intro f
  cases f <;> norm_num [obs_at,valueWord,oddX,oddZ,Matrix.trace,Fin.sum_univ_three]

/-- The odd parity trace which disappears at rank two is a genuinely
    nonzero physical polynomial already on traceless 3×3 matrices. -/
theorem odd_probe_nonzero :
    evalPacket (readAt oddX oddZ) bP-evalPacket (readAt oddX oddZ) cP=2 := by
  norm_num [evalPacket,bP,cP,B,C,obs_at,valueWord,oddX,oddZ,
    Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]

theorem actual_rank3_odd_value :
    (evalSum (readAt oddX oddZ) 3 (rawTerms B singleTrace)-
      evalSum (readAt oddX oddZ) 3 (rawTerms C singleTrace))/9=(-72) := by
  rw [actual_odd_parity (readAt oddX oddZ) odd_probe_traceless,odd_probe_nonzero]
  norm_num

end AdS5CFT4.Perturbative.TwoLoopSpinBit
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_rank2_AB_compatible
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_rank2_BC_compatible
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_rank2_nonplanar_witness

#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_rank3_odd_value

#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_rank2_A_reduced
