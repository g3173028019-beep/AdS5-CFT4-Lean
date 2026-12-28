import AdS5CFT4.SUSY.FullMixedTraceCoordinates
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-! Actual finite-rank relations, not merely the formal
tag list. The positive measured Fock Gram detects all
null coordinate combinations. The resulting quotient
Hamiltonian is equivalent to the true operator restricted
to the span of the original gauge-invariant multitraces. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical BigOperators

def traceKernel (K L N m:ℕ) : Submodule ℂ (TraceCoord K L m) :=
  (traceSynthesis (N:=N)).ker

abbrev TraceQuot (K L N m:ℕ) := TraceCoord K L m ⧸ traceKernel K L N m
abbrev PhysicalTraceSpan (K L N m:ℕ) :=
  (traceSynthesis (K:=K) (L:=L) (N:=N) (m:=m)).range

def traceGram {K L N m:ℕ} (v w:TraceCoord K L m) : ℂ :=
  gram (traceSynthesis (N:=N) v) (traceSynthesis w)

theorem gram_kernel_exact {K L N m:ℕ} (v:TraceCoord K L m) :
    (traceGram (N:=N) v v).re=0 ↔ v∈traceKernel K L N m := by
  change (gram (traceSynthesis (N:=N) v) (traceSynthesis v)).re=0 ↔ traceSynthesis (N:=N) v=0
  constructor
  · intro H
    by_contra K
    have G:=gram_positive (traceSynthesis (N:=N) v) K
    linarith
  · intro H
    rw [H,gram_zero_left]
    rfl

theorem actual_coordinate_adjoint {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) (hh:spinHerm h)
    (v w:TraceCoord K L m) :
    traceGram (N:=N) (coordinateH N h v) w=traceGram (N:=N) v (coordinateH N h w) := by
  have E (x:TraceCoord K L m) : traceSynthesis (N:=N) (coordinateH N h x)=H h (traceSynthesis x) :=
    congrArg (fun T:TraceCoord K L m→ₗ[ℂ]Mix K L N=>T x) (actual_coordinate_intertwine h)
  unfold traceGram
  rw [E,E]
  exact actual_H_adjoint h hh _ _

theorem trace_kernel_invariant {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) :
    traceKernel K L N m ≤ (traceKernel K L N m).comap (coordinateH N h) := by
  intro v hv
  exact coordinate_kernel_stable h v hv

def physicalH {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) :
    Module.End ℂ (TraceQuot K L N m) :=
  (traceKernel K L N m).mapQ (traceKernel K L N m) (coordinateH N h) (trace_kernel_invariant h)

def tracePhysicalEquiv (K L N m:ℕ) : TraceQuot K L N m ≃ₗ[ℂ] PhysicalTraceSpan K L N m :=
  (traceSynthesis (N:=N)).quotKerEquivRange

def traceReal (K L N m:ℕ) : TraceQuot K L N m→ₗ[ℂ]Mix K L N :=
  (PhysicalTraceSpan K L N m).subtype.comp (tracePhysicalEquiv K L N m).toLinearMap

theorem real_injective (K L N m:ℕ) : Function.Injective (traceReal K L N m) :=
  Subtype.val_injective.comp (tracePhysicalEquiv K L N m).injective

lemma read_mk {K L N m:ℕ} (v:TraceCoord K L m) :
    traceReal K L N m ((traceKernel K L N m).mkQ v)=traceSynthesis (N:=N) v :=
  by
    change ((traceSynthesis (K:=K) (L:=L) (N:=N) (m:=m)).quotKerEquivRange (Submodule.Quotient.mk v):Mix K L N)=_
    exact LinearMap.quotKerEquivRange_apply_mk _ v

theorem physical_H_read {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ)
    (v:TraceQuot K L N m) :
    traceReal K L N m (physicalH h v)=H h (traceReal K L N m v) := by
  obtain ⟨w,rfl⟩:∃w,(traceKernel K L N m).mkQ w=v := (traceKernel K L N m).mkQ_surjective v
  have E : physicalH h ((traceKernel K L N m).mkQ w)=(traceKernel K L N m).mkQ (coordinateH N h w) := rfl
  rw [E,read_mk,read_mk]
  exact congrArg (fun A:TraceCoord K L m→ₗ[ℂ]Mix K L N=>A w) (actual_coordinate_intertwine h)

def quotientGram {K L N m:ℕ} (v w:TraceQuot K L N m) : ℂ :=
  gram (traceReal K L N m v) (traceReal K L N m w)

theorem quotientGram_pos {K L N m:ℕ} (v:TraceQuot K L N m) (hv:v≠0) :
    0<(quotientGram v v).re := by
  apply gram_positive
  intro E
  apply hv
  exact real_injective K L N m (by rw [E,map_zero])

theorem physical_adjoint {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) (hh:spinHerm h)
    (v w:TraceQuot K L N m) :
    quotientGram (physicalH h v) w=quotientGram v (physicalH h w) := by
  unfold quotientGram
  rw [physical_H_read,physical_H_read]
  exact actual_H_adjoint h hh _ _

theorem physical_eigen_iff {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ)
    (v:TraceQuot K L N m) (e:ℂ) :
    physicalH h v=e • v ↔ H h (traceReal K L N m v)=e • traceReal K L N m v := by
  constructor
  · intro H
    rw [←physical_H_read,H,map_smul]
  · intro H
    apply real_injective K L N m
    rw [physical_H_read,map_smul,H]

instance coord_finite (K L m:ℕ) : FiniteDimensional ℂ (TraceCoord K L m) :=
  Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℂ ℂ (TraceTag K L m)).symm

instance quot_finite (K L N m:ℕ) : FiniteDimensional ℂ (TraceQuot K L N m) := inferInstance

theorem physical_trace_singlet {K L N m:ℕ} (a b:Fin N) (v:TraceQuot K L N m) :
    G a b (traceReal K L N m v)=0 := by
  obtain ⟨w,rfl⟩:∃w,(traceKernel K L N m).mkQ w=v := (traceKernel K L N m).mkQ_surjective v
  rw [read_mk]
  have H : (G (K:=K) (L:=L) a b).comp (traceSynthesis (N:=N) (m:=m))=0 := by
    apply Finsupp.lhom_ext
    intro t z
    have E:Finsupp.single t z=z • tagVector t.1 t.2 := by simp [tagVector,Finsupp.smul_single]
    simp only [E,LinearMap.comp_apply,map_smul,tagSynthesis,actual_su_perm_singlet,smul_zero,LinearMap.zero_apply]
  exact congrArg (fun T:TraceCoord K L m→ₗ[ℂ]Mix K L N=>T w) H

#print axioms gram_kernel_exact
#print axioms physical_H_read
#print axioms physical_eigen_iff
#print axioms physical_trace_singlet
end AdS5CFT4.SUSY.FullMixed
