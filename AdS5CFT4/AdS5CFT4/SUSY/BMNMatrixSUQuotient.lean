import AdS5CFT4.SUSY.BMNMatrixTraceCenter
import Mathlib.LinearAlgebra.Isomorphisms
/-! Impose traceless SU(N) letter constraints by the actual
polynomial center relation span. Q preserves all such relations,
so its nilpotent action descends to the quotient. This is the
classical finite-rank BMN sector, not the complete dressed
quantum 1/16-BPS cohomology. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open scoped Classical BigOperators
abbrev centerIndex:=(Fl⊕Fl)⊕Unit

def centerRelations (N:ℕ):Submodule (R N) (A N):=
  Submodule.span (R N) {a|∃c:centerIndex,∃b:A N,a=BMNGeneric.prod (centerVar N c) b}

theorem center_generator_mem (N:ℕ) (c:centerIndex) (b:A N):
    BMNGeneric.prod (centerVar N c) b∈centerRelations N :=
  Submodule.subset_span ⟨c,b,rfl⟩

theorem centerRelations_stable (N:ℕ):centerRelations N≤(centerRelations N).comap (Q N):=by
  unfold centerRelations
  apply Submodule.span_le.mpr
  rintro a ⟨c,b,rfl⟩
  change Q N (BMNGeneric.prod (centerVar N c) b)∈centerRelations N
  have E:=BMNGeneric.signed_Leibniz (qcov N) (fvec N) (centerVar N c) b
  change Q N (BMNGeneric.prod (centerVar N c) b)=
    BMNGeneric.prod (Q N (centerVar N c)) b+
      BMNGeneric.prod (BMNGeneric.parity (centerVar N c)) (Q N b) at E
  rw [E,all_center_closed,BMNGeneric.prod_zero_left,zero_add,all_center_parity,BMNGeneric.prod_smul_left]
  exact Submodule.smul_mem _ _ (center_generator_mem N c (Q N b))

abbrev SUletters (N:ℕ):=A N ⧸ centerRelations N
def SUQ (N:ℕ):Module.End (R N) (SUletters N):=
  (centerRelations N).mapQ (centerRelations N) (Q N) (centerRelations_stable N)

theorem SUQ_read (N:ℕ) (a:A N):
    SUQ N ((centerRelations N).mkQ a)=(centerRelations N).mkQ (Q N a):=rfl

theorem SUQ_nilpotent (N:ℕ):SUQ N*SUQ N=0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩:∃a:A N,(centerRelations N).mkQ a=z := (centerRelations N).mkQ_surjective z
  change SUQ N (SUQ N ((centerRelations N).mkQ a))=0
  rw [SUQ_read,SUQ_read]
  have H:=LinearMap.congr_fun (matrix_Q_nilpotent N) a
  change Q N (Q N a)=0 at H
  rw [H,map_zero]

#print axioms centerRelations_stable
#print axioms SUQ_nilpotent
end AdS5CFT4.SUSY.BMNMatrix
