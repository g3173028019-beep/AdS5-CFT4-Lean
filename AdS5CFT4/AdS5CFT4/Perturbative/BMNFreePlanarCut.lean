import AdS5CFT4.Perturbative.BetheColorOrbitCount
import AdS5CFT4.Protected.PlanarTraceLimit
import Mathlib.GroupTheory.Perm.Support.Finset.Card

/-! Actual one-to-two trace leading graph topology. The true
double-line orbit count drops by exactly one precisely for a
transposition; all nontrivial lower-color contractions are
kept separate. The proof uses the minimum-representative
bijection of the original color-loop quotient, rather than
an assumed ribbon-graph genus formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset Equiv.Perm
open AdS5CFT4.Protected.ColorLoops
open AdS5CFT4.Protected.Planar
open AdS5CFT4.Perturbative.BetheColor

variable {n:ℕ}
theorem fixed_rep(p:Equiv.Perm (Fin n))(i:Fin n)(H:p i=i):i∈reps p:=by
  simp only [reps,mem_filter,mem_univ,true_and]
  intro j J
  exact le_of_eq (J.eq_of_left H)

theorem same_rep_eq(p:Equiv.Perm (Fin n)){i j:Fin n}(I:i∈reps p)(J:j∈reps p)(H:p.SameCycle i j):i=j:=by
  rw [←min_rep_self p i I,←min_rep_self p j J,same_min p H]

theorem nonrep_moved(p:Equiv.Perm (Fin n)):(reps p)ᶜ ⊆ p.supportFinset:=by
  intro i I
  rw [mem_supportFinset_iff]
  intro E
  exact (mem_compl.mp I) (fixed_rep p i E)

theorem lost_one_swap(p:Equiv.Perm (Fin n))(H:cycles p+1=n):p.IsSwap:=by
  have C:((reps p)ᶜ).card=1:=by
    rw [Finset.card_compl,Fintype.card_fin,←cycles_computed]
    omega
  obtain ⟨b,E⟩:=Finset.card_eq_one.mp C
  have S:p.supportFinset⊆{b,p.symm b}:=by
    intro i I
    have M:p i≠i:=mem_supportFinset_iff.mp I
    by_cases R:i∈reps p
    · have W:p i∉reps p:=by
        intro J
        exact M (same_rep_eq p R J ((SameCycle.rfl : p.SameCycle i i).apply_right)).symm
      have Q:p i∈(reps p)ᶜ:=mem_compl.mpr W
      rw [E,mem_singleton] at Q
      have V:i=p.symm b:=p.injective (by simpa using Q)
      simp [V]
    · have Q:i∈(reps p)ᶜ:=mem_compl.mpr R
      rw [E,mem_singleton] at Q
      simp [Q]
  have L:p.supportFinset.card≤2:= (Finset.card_le_card S).trans (by
    calc ({b,p.symm b}:Finset (Fin n)).card≤({p.symm b}:Finset (Fin n)).card+1:=Finset.card_insert_le _ _
      _=2:=by simp)
  have N:p≠1:=by
    intro Q
    have V:cycles p=n:=(maximal_loops p).mpr Q
    omega
  exact card_supportFinset_eq_two.mp (le_antisymm L (two_le_card_supportFinset_of_ne_one N))

theorem swap_lost_one(p:Equiv.Perm (Fin n))(H:p.IsSwap):cycles p+1=n:=by
  have S:p.supportFinset.card=2:=card_supportFinset_eq_two.mpr H
  have N:p≠1:=by
    intro E
    rw [E] at S
    simp at S
  have Q:(reps p)ᶜ ⊂ p.supportFinset:=by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨nonrep_moved p,?_⟩
    intro E
    obtain ⟨i,I⟩:=Finset.card_pos.mp (show 0 < p.supportFinset.card by omega)
    let j:=minSite p i
    have J:j∈reps p:=min_rep p i
    have M:p j≠j:=fun W=>(mem_supportFinset_iff.mp I) ((min_member p i).apply_eq_self_iff.mpr W)
    have K:j∈p.supportFinset:=mem_supportFinset_iff.mpr M
    rw [←E] at K
    exact (mem_compl.mp K) J
  have C:=Finset.card_lt_card Q
  rw [Finset.card_compl,Fintype.card_fin,←cycles_computed,S] at C
  have L:=cycles_le p
  have K:cycles p≠n:=fun E=>N ((maximal_loops p).mp E)
  omega

theorem one_cut_iff(p:Equiv.Perm (Fin n)):cycles p+1=n↔p.IsSwap:=
  ⟨lost_one_swap p,swap_lost_one p⟩

/-- For a literal Wick bijection the daughter wiring pulled
back to the parent differs by one outgoing-link transposition
if and only if its true color exponent is length minus one. -/
theorem actual_cut_iff(s t p:Equiv.Perm (Fin n)):
    cycles (loopPerm s t p)+1=n↔∃i j:Fin n,i≠j ∧ p⁻¹*t*p=Equiv.swap i j*s:=by
  rw [one_cut_iff]
  constructor
  · rintro ⟨i,j,H,S⟩
    refine ⟨i,j,H,?_⟩
    unfold loopPerm at S
    have E:=congrArg (fun q:Equiv.Perm (Fin n)=>q*s) S
    simpa [mul_assoc] using E
  · rintro ⟨i,j,H,S⟩
    refine ⟨i,j,H,?_⟩
    unfold loopPerm
    simp [S,mul_assoc]

#print axioms one_cut_iff
#print axioms actual_cut_iff
end AdS5CFT4.Perturbative.BMNFreeSplit
