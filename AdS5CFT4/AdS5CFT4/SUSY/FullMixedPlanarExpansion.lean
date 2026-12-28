import AdS5CFT4.SUSY.FullMixedPlanarColumn
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! True exact finite-color expansion in raw trace coordinates.
Both matrices are independent of N; low-rank trace relations
are handled by the synthesis map, not discarded. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def planarH {K L m:ℕ} (h:LPair K L→LPair K L→ℂ) : Module.End ℂ (TraceCoord K L m) :=
  Finsupp.linearCombination ℂ (routeColumn planarRoutes h)

def nonplanarH {K L m:ℕ} (h:LPair K L→LPair K L→ℂ) : Module.End ℂ (TraceCoord K L m) :=
  Finsupp.linearCombination ℂ (routeColumn nonplanarRoutes h)

theorem coordinate_exact_largeN {K L m:ℕ} {N:ℕ} (hn:0<N) (h:LPair K L→LPair K L→ℂ):
    coordinateH (m:=m) N h=planarH h+(N:ℂ)⁻¹ • nonplanarH h := by
  apply Finsupp.lhom_ext
  intro t z
  have E:(Finsupp.single t z:TraceCoord K L m)=z • tagVector t.1 t.2 := by
    simp [tagVector,Finsupp.smul_single]
  rw [E,map_smul,map_smul]
  congr 1
  change coordinateH N h (tagVector t.1 t.2)=
    planarH h (tagVector t.1 t.2)+(N:ℂ)⁻¹ • nonplanarH h (tagVector t.1 t.2)
  change Finsupp.lsum ℂ (fun v=>(LinearMap.id:ℂ→ₗ[ℂ]ℂ).smulRight (traceColumn N h v))
    (Finsupp.single t 1) = _
  simp only [Finsupp.lsum_single,LinearMap.smulRight_apply,LinearMap.id_coe,id_eq,
    one_smul,planarH,nonplanarH,tagVector,Finsupp.linearCombination_single,Prod.mk.eta]
  exact exact_column hn h t

theorem actual_H_exact_largeN {K L N m:ℕ} (hn:0<N) (h:LPair K L→LPair K L→ℂ)
    (v:TraceCoord K L m):
    H h (traceSynthesis (N:=N) v)=traceSynthesis (planarH h v)+(N:ℂ)⁻¹ • traceSynthesis (nonplanarH h v) := by
  have E:=congrArg (fun A:TraceCoord K L m→ₗ[ℂ]Mix K L N=>A v) (actual_coordinate_intertwine h)
  change traceSynthesis (N:=N) (coordinateH N h v)=H h (traceSynthesis v) at E
  rw [←E,coordinate_exact_largeN hn h]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

#print axioms coordinate_exact_largeN
#print axioms actual_H_exact_largeN
end AdS5CFT4.SUSY.FullMixed
