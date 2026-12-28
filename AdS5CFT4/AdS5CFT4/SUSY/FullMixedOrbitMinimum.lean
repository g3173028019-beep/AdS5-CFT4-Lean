import AdS5CFT4.SUSY.FullMixedWickColorLoops
import Mathlib.GroupTheory.Perm.Cycle.Factors
/-! Computable finite orbit representatives for the literal color
commutator loops. The old loopCount is the quotient by actual
cycles; choose one minimum per orbit with a proven finite reach. -/
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open Finset

def orbitLeast{n:ℕ}(p:TracePerm n)(i:Fin n):Prop:=∀k:Fin (n+2),i≤(p^(k.val)) i

instance {n:ℕ}(p:TracePerm n)(i:Fin n):Decidable (orbitLeast p i):=inferInstanceAs (Decidable (∀k:Fin (n+2),i≤(p^k.val) i))

lemma finite_cycle_reach{n:ℕ}(p:TracePerm n)(i j:Fin n):
    p.SameCycle i j↔∃k:Fin (n+2),(p^k.val) i=j:=by
  constructor
  · intro h
    obtain ⟨k,_,hk,E⟩:=Equiv.Perm.SameCycle.exists_pow_eq p h
    have J:(p.cycleOf i).supportFinset.card≤n:=by
      simpa using Finset.card_le_univ (p.cycleOf i).supportFinset
    exact ⟨⟨k,by omega⟩,E⟩
  · rintro ⟨k,h⟩
    exact ⟨(k.val:ℤ),by simpa using h⟩

lemma orbitLeast_iff{n:ℕ}(p:TracePerm n)(i:Fin n):
    orbitLeast p i↔∀j,p.SameCycle i j→i≤j:=by
  constructor
  · intro h j J;obtain ⟨k,rfl⟩:=(finite_cycle_reach p i j).mp J;exact h k
  · intro h k
    exact h _ ((finite_cycle_reach p i _).mpr ⟨k,rfl⟩)

def orbitMinCount{n:ℕ}(p:TracePerm n):ℕ:= (Finset.univ.filter (orbitLeast p)).card

noncomputable def cycleSet{n:ℕ}(p:TracePerm n)(i:Fin n):Finset (Fin n):=by
  classical
  exact Finset.univ.filter (fun j=>p.SameCycle i j)
lemma cycleSet_mem{n:ℕ}(p:TracePerm n)(i j:Fin n):j∈cycleSet p i↔p.SameCycle i j:=by
  classical
  simp [cycleSet]
lemma cycleSet_nonempty{n:ℕ}(p:TracePerm n)(i:Fin n):(cycleSet p i).Nonempty:=
  ⟨i,(cycleSet_mem p i i).mpr Equiv.Perm.SameCycle.rfl⟩
lemma cycleSet_eq{n:ℕ}(p:TracePerm n){i j:Fin n}(h:p.SameCycle i j):cycleSet p i=cycleSet p j:=by
  ext k
  rw [cycleSet_mem,cycleSet_mem]
  exact ⟨fun H=>h.symm.trans H,fun H=>h.trans H⟩

noncomputable def cycleMin{n:ℕ}(p:TracePerm n)(i:Fin n):Fin n:=(cycleSet p i).min' (cycleSet_nonempty p i)
lemma cycleMin_same{n:ℕ}(p:TracePerm n)(i:Fin n):p.SameCycle i (cycleMin p i):=
  (cycleSet_mem p i _).mp (Finset.min'_mem _ _)
lemma cycleMin_least{n:ℕ}(p:TracePerm n)(i:Fin n):orbitLeast p (cycleMin p i):=by
  rw [orbitLeast_iff]
  intro j h
  exact Finset.min'_le _ _ ((cycleSet_mem p i j).mpr ((cycleMin_same p i).trans h))
lemma cycleMin_id{n:ℕ}(p:TracePerm n)(i:Fin n)(h:orbitLeast p i):cycleMin p i=i:=by
  exact le_antisymm (Finset.min'_le _ _ ((cycleSet_mem p i i).mpr Equiv.Perm.SameCycle.rfl))
    ((orbitLeast_iff p i).mp h _ (cycleMin_same p i))

noncomputable def orbitMinimumEquiv{n:ℕ}(p:TracePerm n):LoopOrbits p≃{i:Fin n // orbitLeast p i} where
  toFun:=Quotient.lift (fun i=>⟨cycleMin p i,cycleMin_least p i⟩) (by
    intro i j h
    apply Subtype.ext
    change cycleMin p i=cycleMin p j
    exact le_antisymm
      (Finset.min'_le _ _ ((cycleSet_mem p i _).mpr (h.trans (cycleMin_same p j))))
      (Finset.min'_le _ _ ((cycleSet_mem p j _).mpr (h.symm.trans (cycleMin_same p i)))))
  invFun i:=Quotient.mk _ i.1
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | h i=>apply Quotient.sound;exact (cycleMin_same p i).symm
  right_inv i:=Subtype.ext (cycleMin_id p i.1 i.2)

theorem actual_loop_minimum_count{n:ℕ}(p:TracePerm n):loopCount p=orbitMinCount p:=by
  classical
  unfold loopCount orbitMinCount
  rw [Fintype.card_congr (orbitMinimumEquiv p),Fintype.card_subtype]

#print axioms finite_cycle_reach
#print axioms orbitMinimumEquiv
#print axioms actual_loop_minimum_count
end AdS5CFT4.SUSY.FullMixed
