import AdS5CFT4.SUSY.FullMixedSUGauss
/-! Finite coordinate Hamiltonian attached to the actual
trace-permutation action. Distinct tagged traces are deliberately
not identified with independent physical operators; the true
Fock synthesis map below detects every finite-rank relation. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

abbrev TraceTag (K L m:ℕ) :=
  (Fin (m+2)→Label K L)×Equiv.Perm (Fin (m+2))
abbrev TraceCoord (K L m:ℕ) := TraceTag K L m→₀ℂ

private def synth {T V:Type*} [AddCommGroup V] [Module ℂ V] (f:T→V) :
    (T→₀ℂ)→ₗ[ℂ]V :=
  Finsupp.lsum ℂ (fun t=>(LinearMap.id : ℂ→ₗ[ℂ]ℂ).smulRight (f t))

private lemma synth_single {T V:Type*} [AddCommGroup V] [Module ℂ V]
    (f:T→V) (t:T) (z:ℂ) : synth f (Finsupp.single t z)=z • f t := by
  rw [synth,Finsupp.lsum_single]
  rfl

def traceSynthesis {K L N m:ℕ} : TraceCoord K L m→ₗ[ℂ]Mix K L N :=
  synth (fun t:TraceTag K L m=>suPermTrace t.1 t.2)

def tagVector {K L m:ℕ} (a:Fin (m+2)→Label K L) (π:Equiv.Perm (Fin (m+2))) : TraceCoord K L m :=
  Finsupp.single (a,π) 1

lemma tagSynthesis {K L N m:ℕ} (a:Fin (m+2)→Label K L) (π:Equiv.Perm (Fin (m+2))) :
    traceSynthesis (N:=N) (tagVector a π)=suPermTrace a π := by
  simp [traceSynthesis,tagVector,synth_single]

def coordinateRoutes {K L m:ℕ} (N:ℕ) (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) : TraceCoord K L m :=
  let s:=secondSlot r j
  let b:=markLabels u a r j
  let τ:=markedOrder r j
  let τ':=swappedMarkedOrder r j
  let t:=tagVector b (reorderTrace (joinTarget π r s) τ)
  let t':=tagVector b (reorderTrace (joinTarget π s r) τ)
  tagVector b (reorderTrace (crossTarget π r s) τ')+
    tagVector b (reorderTrace (crossTarget π r s) τ)-
    (if r=π s then N • t else t)-
    (if s=π r then N • t' else t')

theorem coordinateRoutes_read {K L N m:ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) :
    traceSynthesis (N:=N) (coordinateRoutes N u a π r j)=
      traceRoutes (suWordState (K:=K) (L:=L) (N:=N)) u a π r j := by
  unfold coordinateRoutes traceRoutes
  by_cases H:r=π (secondSlot r j)
  · by_cases J:secondSlot r j=π r
    · simp only [if_pos H,if_pos J,map_add,map_sub,map_nsmul,tagSynthesis]
    · simp only [if_pos H,if_neg J,map_add,map_sub,map_nsmul,tagSynthesis]
  · by_cases J:secondSlot r j=π r
    · simp only [if_neg H,if_pos J,map_add,map_sub,map_nsmul,tagSynthesis]
    · simp only [if_neg H,if_neg J,map_add,map_sub,map_nsmul,tagSynthesis]

def traceColumn {K L m:ℕ} (N:ℕ) (h:LPair K L→LPair K L→ℂ)
    (t:TraceTag K L m) : TraceCoord K L m :=
  ∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,
    ((-1/(2*(N:ℂ)))*h u (t.1 r,t.1 (secondSlot r j))*labelPhase t.1 r j) •
      coordinateRoutes N u t.1 t.2 r j

def coordinateH {K L m:ℕ} (N:ℕ) (h:LPair K L→LPair K L→ℂ) :
    Module.End ℂ (TraceCoord K L m) := synth (traceColumn N h)

theorem actual_coordinate_column {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) (t:TraceTag K L m) :
    traceSynthesis (N:=N) (coordinateH N h (tagVector t.1 t.2))=
      H h (traceSynthesis (tagVector t.1 t.2)) := by
  rw [tagSynthesis]
  simp only [coordinateH,tagVector,synth_single,Prod.mk.eta,one_smul,traceColumn,
    map_sum,map_smul,coordinateRoutes_read]
  exact (actual_H_su_perm_closed h t.1 t.2).symm

theorem actual_coordinate_intertwine {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) :
    (traceSynthesis (K:=K) (L:=L) (N:=N) (m:=m)).comp (coordinateH N h)=
      (H h).comp traceSynthesis := by
  apply Finsupp.lhom_ext
  intro t z
  change traceSynthesis (coordinateH N h (Finsupp.single t z))=
    H h (traceSynthesis (Finsupp.single t z))
  have E:Finsupp.single t z=z • tagVector t.1 t.2 := by simp [tagVector,Finsupp.smul_single]
  rw [E,map_smul,map_smul,map_smul,map_smul,actual_coordinate_column]

lemma coordinate_kernel_stable {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ)
    (v:TraceCoord K L m) (hv:traceSynthesis (N:=N) v=0) :
    traceSynthesis (N:=N) (coordinateH N h v)=0 := by
  have E:=congrArg (fun T:TraceCoord K L m→ₗ[ℂ]Mix K L N=>T v) (actual_coordinate_intertwine h)
  change traceSynthesis (coordinateH N h v)=H h (traceSynthesis v) at E
  rw [E,hv,map_zero]

#print axioms actual_coordinate_column
#print axioms actual_coordinate_intertwine
#print axioms coordinate_kernel_stable
end AdS5CFT4.SUSY.FullMixed
