import AdS5CFT4.SUSY.BMNMatrixTraceAlgebra
import AdS5CFT4.SUSY.BMNMatrixCenterIdeal
import AdS5CFT4.SUSY.BMNMatrixGaugeTrace
/-! The literal gauge multitrace sector survives the
traceless-constraint quotient. Its selected classical
interacting Q action stays within the same physical sector,
and is nilpotent there, with no assumed independent traces. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix

def SUtraceSector (N:ℕ) (z:SUletters N):Prop :=
  ∃a:Poly N,TraceAlg N a∧(centerRelations N).mkQ a.coeff=z

theorem SU_trace_Q_preserves {N:ℕ} {z:SUletters N} (H:SUtraceSector N z):
    SUtraceSector N (SUQ N z) := by
  obtain ⟨a,P,rfl⟩:=H
  refine ⟨polyQ N a,(traceAlg_stable P).1,?_⟩
  rw [SUQ_read]
  rfl

theorem SU_trace_nilpotent {N:ℕ} (z:SUletters N) (H:SUtraceSector N z):
    SUtraceSector N (SUQ N z)∧SUQ N (SUQ N z)=0 := by
  refine ⟨SU_trace_Q_preserves H,?_⟩
  exact LinearMap.congr_fun (SUQ_nilpotent N) z

#print axioms SU_trace_Q_preserves
#print axioms SU_trace_nilpotent
end AdS5CFT4.SUSY.BMNMatrix
