import AdS5CFT4.SUSY.FullMixedFixedTraceZero
import AdS5CFT4.SUSY.AllRankColorSpectrum
import Mathlib.GroupTheory.Perm.Cycle.Type
/-! Eliminate one-cycles in the actual SU(N) colors.
The remaining trace tags have exactly the ordinary non-singleton
trace-count parity given by permutation sign at fixed length.
This does not turn their remaining relations into independent tags. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical BigOperators
open Equiv.Perm Finset

def noSingletons {K L m:ℕ} (t:TraceTag K L m):Prop:=∀i,t.2 i≠i

def dropSingletons {K L m:ℕ}:Module.End ℂ (TraceCoord K L m):=
  Finsupp.linearCombination ℂ (fun t:TraceTag K L m=>if noSingletons t then tagVector t.1 t.2 else 0)

theorem drop_preserves_read {K L N m:ℕ} (hn:0<N):
    (traceSynthesis (K:=K) (L:=L) (N:=N) (m:=m)).comp dropSingletons=traceSynthesis := by
  apply Finsupp.lhom_ext
  intro t z
  change traceSynthesis (N:=N) (dropSingletons (Finsupp.single t z))=traceSynthesis (Finsupp.single t z)
  simp only [dropSingletons,Finsupp.linearCombination_single,map_smul]
  by_cases H:noSingletons t
  · rw [if_pos H]
    have E:Finsupp.single t z=z • tagVector t.1 t.2:=by simp [tagVector,Finsupp.smul_single]
    rw [E,map_smul]
  · have I:∃i,t.2 i=i:=by simpa [noSingletons] using H
    obtain ⟨i,I⟩:=I
    rw [if_neg H,map_zero,smul_zero]
    have E:Finsupp.single t z=z • tagVector t.1 t.2:=by simp [tagVector,Finsupp.smul_single]
    rw [E,map_smul,singleton_tag_kernel hn t i I,smul_zero]

theorem drop_singleton_coordinate {K L m:ℕ} (v:TraceCoord K L m) (t:TraceTag K L m)
    (H:¬noSingletons t):dropSingletons v t=0 := by
  have E:(Finsupp.lapply t).comp dropSingletons= (0:TraceCoord K L m→ₗ[ℂ]ℂ):=by
    apply Finsupp.lhom_ext
    intro w z
    simp only [LinearMap.comp_apply,LinearMap.zero_apply,dropSingletons,Finsupp.linearCombination_single,
      Finsupp.lapply_apply,Finsupp.smul_apply,smul_eq_mul]
    by_cases J:noSingletons w
    · have U:w≠t:=fun R=>H (R ▸ J)
      simp [J,tagVector,U]
    · simp [J]
  exact congrArg (fun M:TraceCoord K L m→ₗ[ℂ]ℂ=>M v) E

theorem deranged_trace_sign {K L m:ℕ} (t:TraceTag K L m) (H:noSingletons t):
    sign t.2=(-1:ℤˣ)^(m+2+t.2.cycleType.card) := by
  have E:t.2.supportFinset=univ := by
    ext i
    simp [Equiv.Perm.mem_supportFinset_iff,H i]
  rw [sign_of_cycleType,sum_cycleType,E,card_univ,Fintype.card_fin]

#print axioms drop_preserves_read
#print axioms drop_singleton_coordinate
#print axioms deranged_trace_sign
end AdS5CFT4.SUSY.FullMixed
