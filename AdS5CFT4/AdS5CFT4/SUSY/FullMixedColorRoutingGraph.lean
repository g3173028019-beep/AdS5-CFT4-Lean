import AdS5CFT4.SUSY.FullMixedColorCutSew
import Mathlib.Data.Fin.Tuple.Basic
/-! Actual color-edge graph identities for the four cut-sew
terms. Replacing two outgoing edges crosswise is a permutation
composition; the equality-constrained route is literally target
rewiring and one free color replacement. No assumed spin-bit
permutation rule. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open SL2Finite (Ix)
open scoped Classical

abbrev ColorTable (m N : ℕ) := Fin m→Ix N

def edgeTable {m N : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N) : ColorTable m N :=
  fun i=>(c i,c (π i))

def crossTarget {m : ℕ} (π : Equiv.Perm (Fin m)) (r s : Fin m) : Equiv.Perm (Fin m) :=
  (Equiv.swap r s).trans π

def joinTarget {m : ℕ} (π : Equiv.Perm (Fin m)) (r s : Fin m) : Equiv.Perm (Fin m) :=
  π.trans (Equiv.swap r (π s))

def crossEdges {m N : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N) (r s : Fin m) : ColorTable m N :=
  Function.update (Function.update (edgeTable π c) r (c r,c (π s))) s (c s,c (π r))

def joinEdges {m N : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N) (r s : Fin m) (z : Fin N) :
    ColorTable m N :=
  Function.update (Function.update (edgeTable π c) r (z,c (π r))) s (c s,z)

theorem actual_cross_edges {m N : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N)
    (r s : Fin m) (h : r≠s) :
    crossEdges π c r s=edgeTable (crossTarget π r s) c := by
  funext i
  by_cases P:i=r
  · subst i
    unfold crossEdges
    rw [Function.update_of_ne h,Function.update_self]
    simp [edgeTable,crossTarget]
  · by_cases Q:i=s
    · subst i
      unfold crossEdges
      rw [Function.update_self]
      simp [edgeTable,crossTarget]
    · unfold crossEdges
      rw [Function.update_of_ne Q,Function.update_of_ne P]
      simp [edgeTable,crossTarget,Equiv.swap_apply_of_ne_of_ne P Q]

/-- The kept targets have the same original color after the
new-value substitution and swap; the case r=t needs no special
assumption, and is responsible for the adjacent-loop factor. -/
lemma joined_target_color {m N : ℕ} (c : Fin m→Fin N)
    (r t j : Fin m) (z : Fin N) (h : c r=c t) (hj : j≠t) :
    Function.update c r z (Equiv.swap r t j)=c j := by
  by_cases H:j=r
  · subst j
    rw [Equiv.swap_apply_left,Function.update_of_ne (Ne.symm hj),h]
  · rw [Equiv.swap_apply_of_ne_of_ne H hj,Function.update_of_ne H]

theorem actual_join_edges {m N : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N)
    (r s : Fin m) (z : Fin N) (hr : r≠s) (h : c r=c (π s)) :
    joinEdges π c r s z=edgeTable (joinTarget π r s) (Function.update c r z) := by
  funext i
  by_cases P:i=r
  · subst i
    unfold joinEdges
    rw [Function.update_of_ne hr,Function.update_self]
    change (z,c (π r))=(Function.update c r z r,
      Function.update c r z (Equiv.swap r (π s) (π r)))
    rw [Function.update_self,joined_target_color c r (π s) (π r) z h (fun E=>hr (π.injective E))]
  · by_cases Q:i=s
    · subst i
      unfold joinEdges
      rw [Function.update_self]
      change (c s,z)=(Function.update c r z s,Function.update c r z (Equiv.swap r (π s) (π s)))
      rw [Function.update_of_ne (Ne.symm hr),Equiv.swap_apply_right,Function.update_self]
    · unfold joinEdges
      rw [Function.update_of_ne Q,Function.update_of_ne P]
      change (c i,c (π i))=(Function.update c r z i,Function.update c r z (Equiv.swap r (π s) (π i)))
      rw [Function.update_of_ne P,joined_target_color c r (π s) (π i) z h (fun E=>Q (π.injective E))]

#print axioms actual_cross_edges
#print axioms actual_join_edges
end AdS5CFT4.SUSY.FullMixed
