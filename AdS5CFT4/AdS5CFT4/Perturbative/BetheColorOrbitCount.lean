import AdS5CFT4.Protected.ColorLoops
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! A computable small-color ribbon certificate from the true
orbit quotient: count exactly the least site of each cycle,
including singleton loops. This is reusable for small Wick
graphs and avoids enumerating all color assignments at each N. -/
namespace AdS5CFT4.Perturbative.BetheColor
open Finset
open AdS5CFT4.Protected.ColorLoops (Orbits cycles)

def cycleSites {n:ℕ}(p:Equiv.Perm (Fin n))(i:Fin n):Finset (Fin n):=
  univ.filter (fun j=>p.SameCycle i j)

theorem in_cycle{n:ℕ}(p:Equiv.Perm (Fin n))(i:Fin n):i∈cycleSites p i:=by
  simp [cycleSites,Equiv.Perm.SameCycle.rfl]

def minSite{n:ℕ}(p:Equiv.Perm (Fin n))(i:Fin n):Fin n:=
  (cycleSites p i).min' ⟨i,in_cycle p i⟩

def reps{n:ℕ}(p:Equiv.Perm (Fin n)):Finset (Fin n):=
  univ.filter (fun i=>∀j:Fin n,p.SameCycle i j→i≤j)

lemma min_member{n:ℕ}(p:Equiv.Perm (Fin n))(i:Fin n):
    p.SameCycle i (minSite p i):=by
  have H:=Finset.min'_mem (cycleSites p i) ⟨i,in_cycle p i⟩
  simpa [cycleSites,minSite] using H

lemma min_bound{n:ℕ}(p:Equiv.Perm (Fin n))(i j:Fin n)(h:p.SameCycle i j):
    minSite p i≤j:=by
  exact Finset.min'_le _ _ (by simp [cycleSites,h])

theorem same_min{n:ℕ}(p:Equiv.Perm (Fin n)) {i j:Fin n}(h:p.SameCycle i j):
    minSite p i=minSite p j:=
  le_antisymm (min_bound p i _ (h.trans (min_member p j)))
    (min_bound p j _ (h.symm.trans (min_member p i)))

theorem min_rep{n:ℕ}(p:Equiv.Perm (Fin n))(i:Fin n):minSite p i∈reps p:=by
  simp only [reps,mem_filter,mem_univ,true_and]
  intro j hj
  exact min_bound p i j ((min_member p i).trans hj)

theorem min_rep_self{n:ℕ}(p:Equiv.Perm (Fin n))(i:Fin n)(h:i∈reps p):minSite p i=i:=by
  have H:∀j:Fin n,p.SameCycle i j→i≤j:=by simpa [reps] using h
  exact le_antisymm (min_bound p i i Equiv.Perm.SameCycle.rfl) (H _ (min_member p i))

noncomputable def orbitReps{n:ℕ}(p:Equiv.Perm (Fin n)):Orbits p≃{i:Fin n//i∈reps p} where
  toFun:=Quotient.lift (fun i=>⟨minSite p i,min_rep p i⟩)
    (fun i j h=>Subtype.ext (same_min p h))
  invFun i:=Quotient.mk _ i.val
  left_inv o:=Quotient.inductionOn o (fun i=>Quotient.sound (min_member p i).symm)
  right_inv i:=Subtype.ext (min_rep_self p i.val i.property)

theorem cycles_computed{n:ℕ}(p:Equiv.Perm (Fin n)):cycles p=(reps p).card:=by
  classical
  rw [cycles,Fintype.card_congr (orbitReps p),Fintype.card_coe]
#print axioms cycles_computed
end AdS5CFT4.Perturbative.BetheColor
