import AdS5CFT4.SUSY.AllRankColorCentralizer
import AdS5CFT4.SUSY.StableColorPhysicalSpan
/-! Complete finite-color graded SU Gauss invariant span on the
actual homogeneous word sector, now with *no* rank-versus-length
restriction. All unstable-rank linear relations remain in the
true Fock synthesis; no independent trace basis is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Matrix Finset
open scoped Classical BigOperators Matrix

lemma trace_read_permSpan {K L N m:ℕ} (c:Marks K L m)
    (T:ColorTensor N (m+2)) (H:T∈permSpan N (m+2)) :
    suRead c T∈traceSpan K L N m := by
  induction H using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨π,rfl⟩:=hx
    change tensorRead suWordState c (permMatrix π)∈traceSpan K L N m
    rw [permutation_trace_read]
    exact Submodule.subset_span ⟨(c,π.symm),rfl⟩
  | zero=>rw [map_zero];exact (traceSpan _ _ _ _).zero_mem
  | add x y _ _ hx hy=>rw [map_add];exact (traceSpan _ _ _ _).add_mem hx hy
  | smul z x _ hx=>rw [map_smul];exact (traceSpan _ _ _ _).smul_mem _ hx

theorem invariant_packet_all_rank {K L N m:ℕ} (P:Packet K L N m)
    (H:∀a b:Fin N,packetAction a b P=0) :
    packetRead P∈traceSpan K L N m := by
  rw [packet_read_apply]
  apply (traceSpan _ _ _ _).sum_mem
  intro c _
  apply trace_read_permSpan
  apply all_rank_Lie_span
  apply units_imply_Lie
  intro a b
  have S:=congrArg (packetMatrix c) (H a b)
  rw [packet_action_coord] at S
  have Z0:packetMatrix c (0:Packet K L N m)=0 := by ext x y;rfl
  rw [Z0] at S
  change totalSlot (unit a b)*packetMatrix c P-packetMatrix c P*totalSlot (unit a b)=0 at S
  exact (sub_eq_zero.mp S).symm

theorem full_gauss_iff_trace {K L N m:ℕ} (v:Mix K L N) :
    v∈wordSpan K L N m∧(∀a b:Fin N,G a b v=0) ↔ v∈traceSpan K L N m := by
  constructor
  · rintro ⟨X,H⟩
    rw [←packet_range_eq_wordSpan] at X
    obtain ⟨P,R,S⟩:=invariant_lift v X H
    rw [←R]
    exact invariant_packet_all_rank P S
  · intro H
    induction H using Submodule.span_induction with
    | mem x hx=>
      obtain ⟨⟨c,π⟩,rfl⟩:=hx
      constructor
      · change (∑x:ColorWord N (m+2),suWordState (List.ofFn (colorWord c π x)))∈wordSpan K L N m
        apply (wordSpan K L N m).sum_mem
        intro y _
        exact Submodule.subset_span ⟨_,rfl⟩
      · exact fun a b=>actual_su_perm_singlet a b c π
    | zero=>exact ⟨(wordSpan K L N m).zero_mem,fun _ _=>map_zero _⟩
    | add x y _ _ hx hy=>exact ⟨(wordSpan K L N m).add_mem hx.1 hy.1,fun a b=>by rw [map_add,hx.2,hy.2,add_zero]⟩
    | smul z x _ hx=>exact ⟨(wordSpan K L N m).smul_mem z hx.1,fun a b=>by rw [map_smul,hx.2,smul_zero]⟩

#print axioms invariant_packet_all_rank
#print axioms full_gauss_iff_trace
end AdS5CFT4.SUSY.StableColor
