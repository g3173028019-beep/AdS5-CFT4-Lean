import AdS5CFT4.SUSY.AllRankColorPhysicalSpan
import AdS5CFT4.SUSY.FullMixedTraceQuotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! Bind complete arbitrary-rank physical Gauss singlet span
to the existing actual finite-color one-loop coordinate
Hamiltonian. Quotient by actual measured null traces,
not an abstract independent-label spin basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed
open scoped Classical BigOperators

theorem true_trace_range {K L N m:ℕ} :
    PhysicalTraceSpan K L N m=traceSpan K L N m := by
  have H:traceSynthesis (K:=K) (L:=L) (N:=N) (m:=m)=
      Finsupp.linearCombination ℂ (fun r:TraceTag K L m=>suPermTrace (N:=N) r.1 r.2) := by
    apply Finsupp.lhom_ext
    intro t z
    have E:Finsupp.single t z=z • tagVector t.1 t.2 := by simp [tagVector,Finsupp.smul_single]
    rw [E,map_smul,tagSynthesis,map_smul]
    simp [tagVector]
  change LinearMap.range traceSynthesis=traceSpan K L N m
  rw [H,Finsupp.range_linearCombination]
  rfl

theorem physical_coordinate_complete {K L N m:ℕ} (v:Mix K L N) :
    v∈wordSpan K L N m∧(∀a b:Fin N,G a b v=0) ↔
      ∃!q:TraceQuot K L N m,traceReal K L N m q=v := by
  rw [full_gauss_iff_trace,←true_trace_range]
  constructor
  · intro H
    let w:PhysicalTraceSpan K L N m:=⟨v,H⟩
    obtain ⟨q,R⟩:=(tracePhysicalEquiv K L N m).surjective w
    have E:traceReal K L N m q=v:=congrArg Subtype.val R
    refine ⟨q,E,?_⟩
    intro p J
    exact real_injective K L N m (J.trans E.symm)
  · rintro ⟨q,rfl,_⟩
    exact (tracePhysicalEquiv K L N m q).property

theorem full_gauss_H_invariant {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) (v:Mix K L N)
    (E:v∈wordSpan K L N m∧∀a b:Fin N,G a b v=0) :
    H h v∈wordSpan K L N m∧∀a b:Fin N,G a b (H h v)=0 := by
  obtain ⟨q,R,_⟩:=(physical_coordinate_complete v).mp E
  apply (physical_coordinate_complete _).mpr
  refine ⟨physicalH h q,?_,?_⟩
  · change traceReal K L N m (physicalH h q)=H h v
    rw [physical_H_read,R]
  · intro p F
    apply real_injective K L N m
    change traceReal K L N m p=traceReal K L N m (physicalH h q)
    change traceReal K L N m p=H h v at F
    rw [F,physical_H_read,R]

#print axioms true_trace_range
#print axioms physical_coordinate_complete
#print axioms full_gauss_H_invariant
end AdS5CFT4.SUSY.StableColor
