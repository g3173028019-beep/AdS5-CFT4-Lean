import AdS5CFT4.SUSY.FullMixedFlavorTraceAction
import AdS5CFT4.SUSY.FullMixedTraceQuotient
/-! Actual linear supercharge on the finite-N physical
multitrace spectral quotient. It preserves the entire true
trace relation kernel (including low-rank trace identities),
so the verified Ward algebra is an honest map on physical
operators, not on a redundant formal trace list. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def flavorColumn {K L m:ℕ} (a b:Label K L) (t:TraceTag K L m) : TraceCoord K L m :=
  ∑i:Fin (m+2),flavorLabelPhase a b t.1 i •
    (if b=t.1 i then tagVector (Function.update t.1 i a) t.2 else 0)

def flavorCoordinate {K L m:ℕ} (a b:Label K L) : Module.End ℂ (TraceCoord K L m) :=
  Finsupp.lsum ℂ (fun t=>(LinearMap.id : ℂ→ₗ[ℂ]ℂ).smulRight (flavorColumn a b t))

lemma flavorColumn_read {K L N m:ℕ} (a b:Label K L) (t:TraceTag K L m) :
    traceSynthesis (N:=N) (flavorColumn a b t)=flavorE a b (suPermTrace t.1 t.2) := by
  rw [actual_flavor_su_trace,flavorColumn,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  by_cases H:b=t.1 i <;> simp [H,tagSynthesis]

theorem flavor_coordinate_intertwine {K L N m:ℕ} (a b:Label K L) :
    (traceSynthesis (N:=N) (m:=m)).comp (flavorCoordinate a b)=
      (flavorE a b).comp traceSynthesis := by
  apply Finsupp.lhom_ext
  intro t z
  change traceSynthesis (flavorCoordinate a b (Finsupp.single t z))=flavorE a b (traceSynthesis (Finsupp.single t z))
  rw [flavorCoordinate,Finsupp.lsum_single]
  change traceSynthesis (z • flavorColumn a b t)=_
  have E:Finsupp.single t z=z • tagVector t.1 t.2 := by simp [tagVector,Finsupp.smul_single]
  rw [E,map_smul,map_smul,map_smul,flavorColumn_read,tagSynthesis]

lemma flavor_relation_stable {K L N m:ℕ} (a b:Label K L) :
    traceKernel K L N m≤(traceKernel K L N m).comap (flavorCoordinate a b) := by
  intro v hv
  change traceSynthesis (N:=N) (flavorCoordinate a b v)=0
  have H:=LinearMap.congr_fun (flavor_coordinate_intertwine (N:=N) (m:=m) a b) v
  change traceSynthesis (N:=N) (flavorCoordinate a b v)=flavorE a b (traceSynthesis v) at H
  rw [H,show traceSynthesis (N:=N) v=0 from hv,map_zero]

def physicalFlavor {K L N m:ℕ} (a b:Label K L) : Module.End ℂ (TraceQuot K L N m) :=
  (traceKernel K L N m).mapQ (traceKernel K L N m) (flavorCoordinate a b) (flavor_relation_stable a b)

theorem physicalFlavor_read {K L N m:ℕ} (a b:Label K L) (v:TraceQuot K L N m) :
    traceReal K L N m (physicalFlavor a b v)=flavorE a b (traceReal K L N m v) := by
  obtain ⟨w,rfl⟩:∃w,(traceKernel K L N m).mkQ w=v := (traceKernel K L N m).mkQ_surjective v
  have E:physicalFlavor a b ((traceKernel K L N m).mkQ w)=
      (traceKernel K L N m).mkQ (flavorCoordinate a b w) := rfl
  rw [E,read_mk,read_mk]
  exact LinearMap.congr_fun (flavor_coordinate_intertwine a b) w

theorem physical_flavor_ward {K L N m:ℕ} (a b:Label K L)
    (h:LPair K L→LPair K L→ℂ) (P:spinEven h) (C:∀u v,densityVariation a b h u v=0) :
    physicalFlavor (N:=N) (m:=m) a b*physicalH h=physicalH h*physicalFlavor a b := by
  have E:comm (flavorE (N:=N) a b) (H h)=0 := by
    rw [actual_flavor_H_covariance a b h P]
    have D:densityVariation a b h=fun _ _=>0 := by funext u v;exact C u v
    rw [D]
    simp [H,coefficient]
  apply LinearMap.ext
  intro v
  change physicalFlavor a b (physicalH h v)=physicalH h (physicalFlavor a b v)
  apply real_injective K L N m
  rw [physicalFlavor_read,physical_H_read,physical_H_read,physicalFlavor_read]
  have H:=LinearMap.congr_fun E (traceReal K L N m v)
  change flavorE a b (FullMixed.H h (traceReal K L N m v))-FullMixed.H h (flavorE a b (traceReal K L N m v))=0 at H
  exact sub_eq_zero.mp H

#print axioms flavor_coordinate_intertwine
#print axioms flavor_relation_stable
#print axioms physical_flavor_ward
end AdS5CFT4.SUSY.FullMixed
