import AdS5CFT4.SUSY.SingletonNumberBasis

/-! The physical C=0 subspace consists exactly of superpositions
supported on the actual five free-letter towers. This follows
from the true occupation basis and diagonal operator, not a
postulated central charge filter on a list of letter labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

def coordinate(t:Occupation):Fock→ₗ[ℂ]ℂ:=
 (Finsupp.lapply t).comp basis.repr.toLinearMap

theorem coord_read(t s:Occupation):
 coordinate t (basis s)=if s=t then 1 else 0:=by
 change basis.repr (basis s) t=if s=t then 1 else 0
 exact basis.repr_self_apply s t

theorem coord_central(t:Occupation):
 (coordinate t).comp central=charge t.1 t.2 • coordinate t:=by
 apply basis.ext
 intro s
 rcases s with ⟨m,u⟩
 simp only [LinearMap.comp_apply,central_read,map_smul,LinearMap.smul_apply,smul_eq_mul,coord_read]
 by_cases H:(m,u)=t
 · subst t;simp
 · simp [H]

theorem actual_legal_support(v:Fock):
 physical v ↔ ∀t:Occupation,¬legal t.1 t.2→basis.repr v t=0:=by
 constructor
 · intro hv t ht
   have H:=LinearMap.congr_fun (coord_central t) v
   change coordinate t (central v)=charge t.1 t.2 • coordinate t v at H
   rw [show central v=0 from hv,map_zero,smul_eq_mul] at H
   have c:charge t.1 t.2≠0:=fun hz=>ht ((charge_zero_iff _ _).mp hz)
   exact (mul_eq_zero.mp H.symm).resolve_left c
 · intro hv
   change central v=0
   apply basis.repr.injective
   ext t
   change coordinate t (central v)=basis.repr 0 t
   have H:=LinearMap.congr_fun (coord_central t) v
   change coordinate t (central v)=charge t.1 t.2 • coordinate t v at H
   rw [H,map_zero,Finsupp.zero_apply,smul_eq_mul]
   by_cases h:legal t.1 t.2
   · rw [(charge_zero_iff _ _).mpr h,zero_mul]
   · exact mul_eq_zero.mpr (Or.inr (hv t h))

/-- Every physical basis vector lies in exactly one of the five
oscillator letter towers of eq. (4.9), with k any number of
genuine symmetrized derivative pairs. -/
theorem five_towers(m:BI→₀ℕ)(s:Finset (Fin 4))(h:legal m s):
 ∃k:ℕ,
 (s.card=0 ∧ na m=k+2 ∧ nb m=k) ∨
 (s.card=1 ∧ na m=k+1 ∧ nb m=k) ∨
 (s.card=2 ∧ na m=k ∧ nb m=k) ∨
 (s.card=3 ∧ na m=k ∧ nb m=k+1) ∨
 (s.card=4 ∧ na m=k ∧ nb m=k+2):=by
 have h4:s.card≤4:=by simpa using card_le_univ s
 unfold legal at h
 refine ⟨min (na m) (nb m),?_⟩
 omega

/-- Actual free dilatation eigenvalues on all five towers:
self-dual tensor, gaugino, scalar, conjugate gaugino and
anti-self-dual tensor respectively. The operator identity
energy_read already acts on the basis. -/
theorem tower_dimensions(m:BI→₀ℕ)(s:Finset (Fin 4))(h:legal m s):
 ∃k:ℕ,
 (s.card=0∧energy (basis (m,s))=((k:ℂ)+2) • basis (m,s)) ∨
 (s.card=1∧energy (basis (m,s))=((k:ℂ)+3/2) • basis (m,s)) ∨
 (s.card=2∧energy (basis (m,s))=((k:ℂ)+1) • basis (m,s)) ∨
 (s.card=3∧energy (basis (m,s))=((k:ℂ)+3/2) • basis (m,s)) ∨
 (s.card=4∧energy (basis (m,s))=((k:ℂ)+2) • basis (m,s)):=by
 obtain ⟨k,T⟩:=five_towers m s h
 refine ⟨k,?_⟩
 rw [energy_read]
 rcases T with ⟨h0,hA,hB⟩|⟨h1,hA,hB⟩|⟨h2,hA,hB⟩|⟨h3,hA,hB⟩|⟨h4,hA,hB⟩
 all_goals simp [*,dim];push_cast;ring

#print axioms coord_central
#print axioms actual_legal_support
#print axioms five_towers
#print axioms tower_dimensions
end AdS5CFT4.SUSY.Singleton
