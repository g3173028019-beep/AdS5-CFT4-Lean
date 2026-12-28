import AdS5CFT4.Perturbative.TwoFlavorWick
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! # A decidable exact four-field sewing census.
Count the least label in each actual permutation orbit; prove this computes
the same quotient cardinal as the measured double-line Wick theorem. -/
namespace AdS5CFT4.Perturbative.Quarter
open Finset Equiv Equiv.Perm
open AdS5CFT4.Protected.ColorLoops
open AdS4CFT3.M2AllRankTraceGram (TraceType)
set_option linter.unusedSimpArgs false
def orbitSet {n : ℕ} (p : TraceType n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (p.SameCycle i)

def least {n : ℕ} (p : TraceType n) (i : Fin n) : Prop :=
  ∀ j, p.SameCycle i j → i≤j

instance {n : ℕ} (p : TraceType n) (i : Fin n) : Decidable (least p i) :=
  inferInstanceAs (Decidable (∀ j, p.SameCycle i j → i≤j))

def orbitCount {n : ℕ} (p : TraceType n) : ℕ := (univ.filter (least p)).card

theorem count_eq {n : ℕ} (p : TraceType n) : orbitCount p=cycles p := by
  classical
  let f : {i : Fin n // least p i} → Orbits p := fun i => Quotient.mk _ i.val
  have hinj : Function.Injective f := by
    intro i j h
    have e : p.SameCycle i.val j.val := Quotient.exact h
    exact Subtype.ext (le_antisymm (i.property _ e) (j.property _ e.symm))
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective q
    have ne : (orbitSet p i).Nonempty := ⟨i,by simp [orbitSet,SameCycle.rfl]⟩
    let a := (orbitSet p i).min' ne
    have aa : p.SameCycle i a := by
      have hm : a ∈ orbitSet p i := Finset.min'_mem _ _
      exact (mem_filter.mp hm).2
    have ha : least p a := by
      intro j hj
      apply Finset.min'_le
      simpa [orbitSet] using aa.trans hj
    exact ⟨⟨a,ha⟩,Quotient.sound aa.symm⟩
  rw [cycles,←Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)]
  exact (Fintype.card_subtype _).symm

def f2 (i : Fin 4) : Bool := @decide ((2 : ℕ) ≤ i.val) _
def sewings : Finset (TraceType 4) :=
  {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}

theorem sewings_exact (p : TraceType 4) : f2 ∘ p=f2 ↔ p∈sewings := by
  have h : f2 ∘ p=f2 ↔ ∀ i, f2 (p i)=f2 i := ⟨fun h i=>congrFun h i,fun h=>funext h⟩
  rw [h]
  exact (show ∀ p : TraceType 4, (∀ i, f2 (p i)=f2 i) ↔ p∈sewings by decide) p

-- The ordered fields are X,X,Z,Z. Labels 0…6 refer respectively to
-- Tr(XX)Tr(ZZ), Tr(XZ)^2, Tr(XXZZ), Tr(XZXZ),
-- Tr(XX)(Tr Z)^2, Tr(ZZ)(Tr X)^2, Tr(XZ)Tr X Tr Z.
def wiring : Fin 7 → TraceType 4
  | 0 => swap 0 1 * swap 2 3
  | 1 => swap 0 2 * swap 1 3
  | 2 => swap 0 3 * swap 0 2 * swap 0 1
  | 3 => swap 0 3 * swap 0 1 * swap 0 2
  | 4 => swap 0 1
  | 5 => swap 2 3
  | _ => swap 0 2

def census (a b : Fin 7) (c : Fin 5) : ℕ :=
  (sewings.filter (fun p => orbitCount (loopPerm (wiring a) (wiring b) p) = c.val)).card

end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.count_eq
#print axioms AdS5CFT4.Perturbative.Quarter.sewings_exact
