import AdS5CFT4.SUSY.CoulombMHVAllLocality
/-! Arbitrary number of external legs with the needed distinct
shift/comparison labels. Source arXiv:1505.07093 §2.1. Given
the physical local SU(4)-invariant MHV Ward form on each
regular shift chart, F^n and D²F^n are independently absent
at all such multiplicities, not merely at six points. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset Polynomial
open scoped BigOperators
variable {n:ℕ}
theorem actual_MHV_obstruction (u v:S n)(r s t a b:Fin n)(ξ:Weyl)
    (ha:a≠r∧a≠s∧a≠t)(hb:b≠r∧b≠s∧b≠t)
    (S0:slope u v r s t ξ r s≠0)(C0:bracket u a b≠0)
    (P Q:Polynomial ℂ)(D:P.natDegree≤3)
    (W:∀z:ℂ,bracket (shift u v r s t ξ z) r s≠0→∃c:ℂ,
      P.eval z=gluonComponent r s (c • delta8Grade (shift u v r s t ξ z)) ∧
      Q.eval z=gluonComponent a b (c • delta8Grade (shift u v r s t ξ z))):P=0:=by
  apply CoulombSix.no_degree_three (bracket u r s) (slope u v r s t ξ r s) (bracket u a b)
    S0 C0 P Q D
  intro z Z
  have E:(C (slope u v r s t ξ r s)*X+C (bracket u r s):Polynomial ℂ).eval z=
      bracket (shift u v r s t ξ z) r s:=anglePoly_eval u v r s t ξ (r,s) z
  obtain ⟨c,A,B⟩:=W z (E ▸ Z)
  rw [E,A,B,dressed_gluon_component,dressed_gluon_component,unchanged u v r s t a b ξ z ha hb]
  ring

theorem absent_local_MHV {I:Type*}[Fintype I](p:ℕ)(Hp:p≤1)(u v:S n)
    (r s t a b:Fin n)(hr:r≠s)(ht:r≠t)(hs:s≠t)
    (ha:a≠r∧a≠s∧a≠t)(hb:b≠r∧b≠s∧b≠t)
    (H:bracket u r s≠0)(J:bracket u a b≠0)(K:bracket v s t≠0∨bracket v t r≠0)
    (c:I→ℂ)(w:I→LocalTerm n)(phys:∀i,physicalTerm p r s (w i))
    (W:∀ξ:Weyl,∃Q:Polynomial ℂ,∀z:ℂ,
      bracket (shift u v r s t ξ z) r s≠0→∃h:ℂ,
      (∑i:I,c i*physicalWord (shift u v r s t ξ z) v (w i))=
        gluonComponent r s (h • delta8Grade (shift u v r s t ξ z)) ∧
      Q.eval z=gluonComponent a b (h • delta8Grade (shift u v r s t ξ z))):
    (∑i:I,c i*physicalWord u v (w i))=0:=by
  obtain ⟨ξ,B⟩:=moving u v r s t hr ht hs H K
  obtain ⟨Q,T⟩:=W ξ
  let P:=shiftedLocal u v r s t ξ c w
  have D:P.natDegree≤3:=(local_degree p u v r s t ξ c w phys).trans (by omega)
  have E:P=0:=actual_MHV_obstruction u v r s t a b ξ ha hb B J P Q D (by
    intro z hz
    have hT:=T z hz
    change ∃h:ℂ,(shiftedLocal u v r s t ξ c w).eval z=_∧_
    rw [actual_local_eval]
    exact hT)
  have F:P.eval 0=0:=by rw [E,eval_zero]
  change (shiftedLocal u v r s t ξ c w).eval 0=0 at F
  rw [actual_local_eval] at F
  have Z:shift u v r s t ξ 0=u:=by
    funext i j
    simp [shift]
  simpa only [Z] using F

#print axioms actual_MHV_obstruction
#print axioms absent_local_MHV
end AdS5CFT4.SUSY.Ward.CoulombAll
