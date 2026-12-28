import AdS5CFT4.SUSY.AnalyticWardEuler

/-! Leading odd Ward equation on actual exterior coordinates, at a
generic separated bosonic point (or over the rational function field).
The differential Ward operators' lowest-degree terms are constant
odd contractions; higher-degree terms and the bosonic derivatives
cannot contribute to the degree d-1 part of a solution beginning at d.
We assume this physical Ward equation, and do not assume absence
of nilpotent invariants or uniqueness from the body. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R][CharZero R]{I:Type*}[Fintype I][DecidableEq I][LinearOrder I]
def part(d:ℕ)(e:Grass R I):Grass R I:=
 ∑s:Finset I,(if s.card=d then coeff e s else 0) • grassBasis s
lemma coeff_part(d:ℕ)(e:Grass R I)(s:Finset I):
 coeff (part d e) s=if s.card=d then coeff e s else 0:=by
 classical
 unfold part
 change grassBasis.repr (∑t:Finset I,(if t.card=d then coeff e t else 0) • grassBasis t) s=_
 rw [map_sum]
 change (Finsupp.lapply s : (Finset I →₀ R)→ₗ[R] R) (∑t:Finset I,grassBasis.repr ((if t.card=d then coeff e t else 0) • grassBasis t))=_
 rw [map_sum]
 change (∑t:Finset I,grassBasis.repr ((if t.card=d then coeff e t else 0) • grassBasis t) s)=_
 have E:∀t:Finset I,grassBasis.repr ((if t.card=d then coeff e t else 0) • grassBasis t) s=
   if t=s then (if t.card=d then coeff e t else 0) else 0:=by
  intro t
  rw [map_smul]
  change (if t.card=d then coeff e t else 0)*(grassBasis.repr (grassBasis t) s)=_
  rw [Module.Basis.repr_self_apply]
  by_cases H:t=s <;>simp [H]
 simp_rw [E]
 simp
lemma part_homogeneous(d:ℕ)(e:Grass R I):homogeneous d (part d e):=by
 intro s h
 rw [coeff_part,if_neg h]
lemma coeff_all_zero(e:Grass R I)(h:∀s:Finset I,coeff e s=0):e=0:=by
 rw [←basis_sum e]
 simp [h]
lemma lowest_piece(e:Grass R I)(nz:e≠0)(bottom:coeff e ∅=0):
 ∃d:ℕ,0<d∧(∀s:Finset I,s.card<d→coeff e s=0)∧part d e≠0:=by
 classical
 have ex:∃s:Finset I,coeff e s≠0:=by
  by_contra h
  push_neg at h
  exact nz (coeff_all_zero e h)
 let P:ℕ→Prop:=fun d=>∃s:Finset I,s.card=d∧coeff e s≠0
 have H:∃d,P d:=by
  obtain ⟨s,hs⟩:=ex
  exact ⟨s.card,s,rfl,hs⟩
 obtain ⟨s,hs,hc⟩:=Nat.find_spec H
 refine ⟨Nat.find H,?_,?_,?_⟩
 · by_contra q
   have E:s.card=0:=hs.trans (Nat.eq_zero_of_not_pos q)
   exact hc (by simpa [Finset.card_eq_zero.mp E] using bottom)
 · intro t ht
   by_contra z
   have D:Nat.find H≤t.card:=Nat.find_min' H (show P t.card from ⟨t,rfl,z⟩)
   omega
 · intro z
   have E:=congrArg (fun f:Grass R I=>coeff f s) z
   rw [coeff_part,if_pos hs] at E
   exact hc (by simpa [coeff] using E)

def directionalContract(v:OddVec R I)(e:Grass R I):Grass R I:=∑i:I,v i • pick i e
lemma directional_basis(i:I)(e:Grass R I):directionalContract (Pi.single i 1) e=pick i e:=by
 classical
 unfold directionalContract
 simp [Pi.single_apply,ite_smul]
/-- This is the degree-(d-1) component of the Ward equation for
a field beginning at degree d: no higher odd components contribute.
It must hold at every d before selecting the least nonzero one. -/
def LowestWard {U:Type*}(orbit:U→OddVec R I)(e:Grass R I):Prop:=
 ∀d:ℕ,0<d→(∀s:Finset I,s.card<d→coeff e s=0)→
   ∀u:U,directionalContract (orbit u) (part d e)=0

theorem nilpotent_absence {U:Type*}(orbit:U→OddVec R I)
 (surj:Function.Surjective orbit)(e:Grass R I)(bottom:coeff e ∅=0)
 (Ward:LowestWard orbit e):e=0:=by
 by_contra nz
 obtain ⟨d,hd,lower,hpart⟩:=lowest_piece e nz bottom
 apply hpart (positive_common_contraction hd (part_homogeneous d e) ?_)
 intro i
 obtain ⟨u,hu⟩:=surj (Pi.single i 1)
 have H:=Ward d hd lower u
 rwa [hu,directional_basis] at H
#print axioms coeff_part
#print axioms lowest_piece
#print axioms nilpotent_absence
end AdS5CFT4.SUSY.AnalyticWard
