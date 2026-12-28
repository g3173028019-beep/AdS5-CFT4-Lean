import AdS5CFT4.Localization.OrientifoldPfaffianMatching
/-! # Exact cover of all original matrix indices
The recursive Pfaffian summand is not just a square-free subset of
edges with a prescribed count. Each original color vertex occurs in
exactly one paired edge, because the remaining vertices lift through
an exact ordered complement of the first selected pair. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.OrientifoldPfaffianMatching

def touches{n:ℕ}(e:Edge n)(i:Fin (2*n)):Prop:=e.val.1=i∨e.val.2=i
theorem lift_exact{n:ℕ}(p:Fin (2*n+1))(v:Fin (2*(n+1))):
    v=0∨v=p.succ∨∃j:Fin (2*n),v=vertexLift p j:=by
  cases v using Fin.cases with
  | zero=>exact Or.inl rfl
  | succ j=>
    cases j using Fin.succAboveCases p with
    | x=>exact Or.inr (Or.inl rfl)
    | p j=>exact Or.inr (Or.inr ⟨j,rfl⟩)

theorem lift_touches{n:ℕ}(p:Fin (2*n+1))(e:Edge n)(i:Fin (2*n)):
    touches (edgeLift p e) (vertexLift p i)↔touches e i:=by
  change (vertexLift p e.val.1=vertexLift p i∨vertexLift p e.val.2=vertexLift p i) ↔
    (e.val.1=i∨e.val.2=i)
  exact or_congr (lift_strict p).injective.eq_iff (lift_strict p).injective.eq_iff

theorem no_zero{n:ℕ}(p:Fin (2*n+1))(e:Edge n):¬touches (edgeLift p e) 0:=by
  intro H
  rcases H with H|H
  · exact (ne_of_gt (lift_positive p e.val.1)) H
  · exact (ne_of_gt (lift_positive p e.val.2)) H
theorem no_partner{n:ℕ}(p:Fin (2*n+1))(e:Edge n):¬touches (edgeLift p e) p.succ:=by
  intro H
  rcases H with H|H
  · exact lift_avoid p e.val.1 H
  · exact lift_avoid p e.val.2 H
theorem first_no_lift{n:ℕ}(p:Fin (2*n+1))(i:Fin (2*n)):¬touches (firstEdge p) (vertexLift p i):=by
  intro H
  rcases H with H|H
  · exact (ne_of_gt (lift_positive p i)) H.symm
  · exact lift_avoid p i H.symm

theorem actual_perfect_cover:∀(n:ℕ)(m:Matching n)(v:Fin (2*n)),
    ∃! e:Edge n,e∈edges n m∧touches e v
  | 0,m,v=>Fin.elim0 v
  | n+1,m,v=>by
    rcases lift_exact m.1 v with V|V|⟨i,V⟩
    · subst v
      refine ⟨firstEdge m.1,⟨by rw [edges];exact mem_insert_self ..,Or.inl rfl⟩,?_⟩
      intro e E
      rw [edges,mem_insert] at E
      rcases E.1 with H|H
      · exact H
      · obtain ⟨q,_,rfl⟩:=mem_map.mp H
        exact (no_zero _ q E.2).elim
    · subst v
      refine ⟨firstEdge m.1,⟨by rw [edges];exact mem_insert_self ..,Or.inr rfl⟩,?_⟩
      intro e E
      rw [edges,mem_insert] at E
      rcases E.1 with H|H
      · exact H
      · obtain ⟨q,_,rfl⟩:=mem_map.mp H
        exact (no_partner _ q E.2).elim
    · subst v
      obtain ⟨a,A,U⟩:=actual_perfect_cover n m.2 i
      refine ⟨edgeLift m.1 a,⟨?_,(lift_touches ..).2 A.2⟩,?_⟩
      · rw [edges,mem_insert]
        exact Or.inr (mem_map.mpr ⟨a,A.1,rfl⟩)
      · intro e E
        rw [edges,mem_insert] at E
        rcases E.1 with H|H
        · subst e;exact (first_no_lift _ _ E.2).elim
        · obtain ⟨q,Q,rfl⟩:=mem_map.mp H
          rw [U q ⟨Q,(lift_touches ..).1 E.2⟩]

#print axioms lift_exact
#print axioms actual_perfect_cover
end AdS5CFT4.Localization.OrientifoldPfaffianMatching
