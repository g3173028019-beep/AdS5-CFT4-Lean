import AdS5CFT4.SUSY.FullMixedPlanarRoutes
import Mathlib.GroupTheory.Perm.Sign
/-! Planar routing preserves the original trace permutation
up to reordering of graded word slots. Every nonplanar surviving
route changes one transposition, hence changes the trace-count
parity at fixed length. This is an exact statement about the raw
tag graph before imposing physical trace relations. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open scoped Classical BigOperators
lemma sign_reorderTrace {m:ℕ} (π τ:Equiv.Perm (Fin m)):
    sign (reorderTrace π τ)=sign π := sign_trans_trans_symm π τ
lemma sign_crossTarget {m:ℕ} (π:Equiv.Perm (Fin m)) (r s:Fin m) (H:r≠s):
    sign (crossTarget π r s)=-sign π := by
  rw [crossTarget,sign_trans,sign_swap H]
  simp
lemma sign_joinTarget {m:ℕ} (π:Equiv.Perm (Fin m)) (r s:Fin m) (H:r≠π s):
    sign (joinTarget π r s)=-sign π := by
  rw [joinTarget,sign_trans,sign_swap H]
  simp

theorem planar_support {K L m:ℕ} (u:LPair K L) (t w:TraceTag K L m)
    (r:Fin (m+2)) (j:Fin (m+1)) (H:sign w.2≠sign t.2):
    planarRoutes u t.1 t.2 r j w=0 := by
  have H1:w≠(markLabels u t.1 r j,reorderTrace t.2 (markedOrder r j)) := by
    intro E
    apply H
    have W:=congrArg (fun q:TraceTag K L m=>sign q.2) E
    simpa only [sign_reorderTrace] using W
  have Z:tagVector (markLabels u t.1 r j) (reorderTrace t.2 (markedOrder r j)) w=0 := by
    simp [tagVector,Ne.symm H1]
  unfold planarRoutes
  dsimp only
  by_cases P:r=t.2 (secondSlot r j)
  · by_cases Q:secondSlot r j=t.2 r
    · simp only [if_pos P,if_pos Q,Finsupp.sub_apply,Finsupp.zero_apply,Z,sub_zero]
    · simp only [if_pos P,if_neg Q,Finsupp.sub_apply,Finsupp.zero_apply,Z,sub_zero]
  · by_cases Q:secondSlot r j=t.2 r
    · simp only [if_neg P,if_pos Q,Finsupp.sub_apply,Finsupp.zero_apply,Z,sub_zero]
    · simp only [if_neg P,if_neg Q,Finsupp.sub_apply,Finsupp.zero_apply,Z,sub_zero]

theorem nonplanar_support {K L m:ℕ} (u:LPair K L) (t w:TraceTag K L m)
    (r:Fin (m+2)) (j:Fin (m+1)) (H:sign w.2≠-sign t.2):
    nonplanarRoutes u t.1 t.2 r j w=0 := by
  have Z (π τ:Equiv.Perm (Fin (m+2))) (hp:sign π=-sign t.2):
      tagVector (markLabels u t.1 r j) (reorderTrace π τ) w=0 := by
    have H1:w≠(markLabels u t.1 r j,reorderTrace π τ) := by
      intro E
      apply H
      have W:=congrArg (fun q:TraceTag K L m=>sign q.2) E
      simpa only [sign_reorderTrace,hp] using W
    simp [tagVector,Finsupp.single_apply,Ne.symm H1]
  have C:=sign_crossTarget t.2 r (secondSlot r j) (Ne.symm (second_ne_first r j))
  unfold nonplanarRoutes
  dsimp only
  by_cases P:r=t.2 (secondSlot r j)
  · by_cases Q:secondSlot r j=t.2 r
    · simp only [if_pos P,if_pos Q,Finsupp.add_apply,Finsupp.sub_apply,Z _ _ C,Finsupp.zero_apply,add_zero,sub_zero]
    · simp only [if_pos P,if_neg Q,Finsupp.add_apply,Finsupp.sub_apply,Z _ _ C,Finsupp.zero_apply,
        Z _ _ (sign_joinTarget _ _ _ Q),add_zero,sub_zero]
  · by_cases Q:secondSlot r j=t.2 r
    · simp only [if_neg P,if_pos Q,Finsupp.add_apply,Finsupp.sub_apply,Z _ _ C,Finsupp.zero_apply,
        Z _ _ (sign_joinTarget _ _ _ P),add_zero,sub_zero]
    · simp only [if_neg P,if_neg Q,Finsupp.add_apply,Finsupp.sub_apply,Z _ _ C,
        Z _ _ (sign_joinTarget _ _ _ P),Z _ _ (sign_joinTarget _ _ _ Q),add_zero,sub_zero]

#print axioms planar_support
#print axioms nonplanar_support
end AdS5CFT4.SUSY.FullMixed
