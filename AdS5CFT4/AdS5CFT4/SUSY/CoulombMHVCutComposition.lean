import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Complex.Basic
/-! Exact ordered chain combinatorics: for Q plus-helicity pairs,
a positive composition of Q specifies the sizes of groups at
successive vertices. The true cut subset has cardinal length−1,
so alternating signs cancel whenever Q>1. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset
open scoped Classical BigOperators
def interior (q:ℕ):Fin (q-1)↪Fin (q+1) where
  toFun i:=⟨i.val+1,by have H:=i.isLt;omega⟩
  inj' :=by intro i j E;apply Fin.ext; have H:=congrArg Fin.val E; change i.val+1=j.val+1 at H;omega
def cutEquiv (q:ℕ):Composition q≃Finset (Fin (q-1)):=
  (compositionEquiv q).trans (compositionAsSetEquiv q)

lemma boundary_read (q:ℕ)(s:Finset (Fin (q-1))):
    ((compositionAsSetEquiv q).symm s).boundaries=
      insert 0 (insert (Fin.last q) (s.map (interior q))) :=by
  ext i
  simp only [compositionAsSetEquiv,Equiv.coe_fn_symm_mk,Set.toFinset_ofPred,mem_filter,
    mem_univ,true_and,mem_insert,mem_map]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨j,J,E⟩
    exact ⟨j,J,Fin.ext E.symm⟩
  · rintro ⟨j,J,E⟩
    exact ⟨j,J,(congrArg Fin.val E).symm⟩

lemma interior_ne_zero (q:ℕ)(i:Fin (q-1)):interior q i≠0:=by
  intro H
  have E:=congrArg Fin.val H
  change i.val+1=0 at E
  omega
lemma interior_ne_last (q:ℕ)(i:Fin (q-1)):interior q i≠Fin.last q:=by
  intro H
  have E:=congrArg Fin.val H
  change i.val+1=q at E
  have T:=i.isLt
  omega

lemma boundary_card (q:ℕ)(H:0<q)(s:Finset (Fin (q-1))):
    ((compositionAsSetEquiv q).symm s).boundaries.card=s.card+2:=by
  have A:Fin.last q∉s.map (interior q):=by
    rintro h
    obtain ⟨i,_,E⟩:=mem_map.mp h
    exact interior_ne_last q i E
  have B:(0:Fin (q+1))∉insert (Fin.last q) (s.map (interior q)):=by
    simp only [mem_insert,not_or]
    refine ⟨?_,?_⟩
    · intro J
      have E:=congrArg Fin.val J
      change 0=q at E
      omega
    · rintro h
      obtain ⟨i,_,E⟩:=mem_map.mp h
      exact interior_ne_zero q i E
  rw [boundary_read,card_insert_of_notMem B,card_insert_of_notMem A,card_map]

theorem actual_cut_count (q:ℕ)(H:0<q)(c:Composition q):
    (cutEquiv q c).card=c.length-1:=by
  have E:=boundary_card q H (cutEquiv q c)
  change ((compositionAsSetEquiv q).symm (compositionAsSetEquiv q (compositionEquiv q c))).boundaries.card=_ at E
  rw [Equiv.symm_apply_apply] at E
  change c.toCompositionAsSet.boundaries.card=_ at E
  rw [CompositionAsSet.card_boundaries_eq_succ_length,Composition.toCompositionAsSet_length] at E
  omega

theorem alternating_cuts (q:ℕ)(H:1<q):
    ∑s:Finset (Fin (q-1)),(-1:ℂ)^s.card=0:=by
  have J:(univ:Finset (Fin (q-1))).Nonempty:=by
    exact ⟨⟨0,by omega⟩,mem_univ _⟩
  have E: (∑s ∈ (univ:Finset (Fin (q-1))).powerset,(-1:ℤ)^s.card)=0:=
    sum_powerset_neg_one_pow_card_of_nonempty J
  have F:(∑s:Finset (Fin (q-1)),(-1:ℤ)^s.card)=0:=by
    simpa only [powerset_univ] using E
  have T:=congrArg (fun z:ℤ=>(z:ℂ)) F
  push_cast at T
  exact T

#print axioms actual_cut_count
#print axioms alternating_cuts
end AdS5CFT4.SUSY.Ward.CoulombAll
