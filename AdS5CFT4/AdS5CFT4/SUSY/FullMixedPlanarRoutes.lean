import AdS5CFT4.SUSY.FullMixedTraceCoordinates
/-! Exact separation of the original arbitrary graded finite-color
cut/sew density into planar adjacent terms and 1/N terms. The
rank-independent route coefficients come from actual finite sums,
not a formal topological assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def planarRoutes {K L m:ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) : TraceCoord K L m :=
  let s:=secondSlot r j
  let b:=markLabels u a r j
  let τ:=markedOrder r j
  (0:TraceCoord K L m) - (if r=π s then tagVector b (reorderTrace π τ) else 0) -
    (if s=π r then tagVector b (reorderTrace π τ) else 0)

def nonplanarRoutes {K L m:ℕ} (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)) : TraceCoord K L m :=
  let s:=secondSlot r j
  let b:=markLabels u a r j
  let τ:=markedOrder r j
  let τ':=swappedMarkedOrder r j
  tagVector b (reorderTrace (crossTarget π r s) τ')+
    tagVector b (reorderTrace (crossTarget π r s) τ)-
    (if r=π s then 0 else tagVector b (reorderTrace (joinTarget π r s) τ))-
    (if s=π r then 0 else tagVector b (reorderTrace (joinTarget π s r) τ))

lemma adjacent_join {m:ℕ} (π:Equiv.Perm (Fin m)) (r s:Fin m) (h:r=π s):
    joinTarget π r s=π := by
  simp [joinTarget,h]

theorem exact_routes {K L m:ℕ} (N:ℕ) (u:LPair K L) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (r:Fin (m+2)) (j:Fin (m+1)):
    coordinateRoutes N u a π r j=(N:ℂ) • planarRoutes u a π r j+nonplanarRoutes u a π r j := by
  unfold coordinateRoutes planarRoutes nonplanarRoutes
  dsimp only
  by_cases H:r=π (secondSlot r j)
  · rw [adjacent_join _ _ _ H]
    by_cases J:secondSlot r j=π r
    · rw [adjacent_join _ _ _ J]
      simp only [if_pos H,if_pos J,Nat.cast_smul_eq_nsmul,smul_sub,nsmul_zero]
      abel
    · simp only [if_pos H,if_neg J,Nat.cast_smul_eq_nsmul,smul_sub,smul_neg,smul_zero,sub_zero]
      abel
  · by_cases J:secondSlot r j=π r
    · rw [adjacent_join _ _ _ J]
      simp only [if_neg H,if_pos J,Nat.cast_smul_eq_nsmul,smul_sub,smul_neg,smul_zero,neg_zero]
      abel
    · simp [H,J]

#print axioms exact_routes
end AdS5CFT4.SUSY.FullMixed
