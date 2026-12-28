import AdS5CFT4.SUSY.StableColorPacket
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
/-! Orthogonal invariant lift of arbitrary Gauss-singlet Fock
states from the actual finite synthesis range. The kernel is
stable under all color matrix units *and their transposed adjoints*.
Consequently its positive orthogonal complement is stable and
every physical singlet has a coefficient lift which is itself
annihilated by all infinitesimal color generators. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Matrix Finset Submodule
open scoped Classical BigOperators Matrix

theorem invariant_lift {K L N m:ℕ} (v:Mix K L N)
    (X:v∈LinearMap.range (packetRead (K:=K) (L:=L) (N:=N) (m:=m)))
    (H:∀a b:Fin N,G a b v=0) :
    ∃P:Packet K L N m,packetRead P=v∧∀a b:Fin N,packetAction a b P=0 := by
  obtain ⟨P,HP⟩:=X
  let S:=LinearMap.ker (packetRead (K:=K) (L:=L) (N:=N) (m:=m))
  obtain ⟨w,hw,P',hP',decomp⟩:=S.exists_add_mem_mem_orthogonal P
  have W:packetRead w=0 := hw
  have R:packetRead P'=v := by
    rw [decomp,map_add,W,zero_add] at HP
    exact HP
  refine ⟨P',R,?_⟩
  intro a b
  have E:packetAction a b P'∈S := by
    change packetRead _=0
    rw [packet_gauss,R,H]
  have E':packetAction a b P'∈Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [←packet_action_adjoint b a]
    apply (Submodule.mem_orthogonal S P').mp hP'
    change packetRead (packetAction b a u)=0
    have U:packetRead u=0:=hu
    rw [packet_gauss,U,map_zero]
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal S _).mp E' _ E)

theorem invariant_packet_traces {K L N m:ℕ} (h:m+2≤N) (P:Packet K L N m)
    (H:∀a b:Fin N,packetAction a b P=0) :
    packetRead P=
      ∑c:Marks K L m,∑π:Equiv.Perm (Fin (m+2)),seedCoeff h (packetMatrix c P) π • suPermTrace c π.symm := by
  rw [packet_read_apply]
  apply sum_congr rfl
  intro c _
  apply stable_invariant_projected_traces h
  have Z:centralizesLie (packetMatrix c P) := by
    apply units_imply_Lie
    intro a b
    have S:=congrArg (packetMatrix c) (H a b)
    rw [packet_action_coord] at S
    have Z0:packetMatrix c (0:Packet K L N m)=0 := by ext x y;rfl
    rw [Z0] at S
    change totalSlot (unit a b)*packetMatrix c P-packetMatrix c P*totalSlot (unit a b)=0 at S
    exact (sub_eq_zero.mp S).symm
  intro A _
  exact Lie_implies_all _ Z A

theorem stable_physical_trace_span {K L N m:ℕ} (h:m+2≤N) (v:Mix K L N)
    (X:v∈LinearMap.range (packetRead (K:=K) (L:=L) (N:=N) (m:=m)))
    (H:∀a b:Fin N,G a b v=0) :
    ∃q:Marks K L m→Equiv.Perm (Fin (m+2))→ℂ,
      v=∑c:Marks K L m,∑π:Equiv.Perm (Fin (m+2)),q c π • suPermTrace c π.symm := by
  obtain ⟨P,R,S⟩:=invariant_lift v X H
  exact ⟨fun c π=>seedCoeff h (packetMatrix c P) π,R.symm.trans (invariant_packet_traces h P S)⟩

#print axioms invariant_lift
#print axioms invariant_packet_traces
#print axioms stable_physical_trace_span
end AdS5CFT4.SUSY.StableColor
