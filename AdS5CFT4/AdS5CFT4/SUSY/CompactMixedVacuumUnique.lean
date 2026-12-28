import AdS5CFT4.SUSY.CompactMixedOccupationSpectrum
import AdS5CFT4.SUSY.CompactMixedThermalPositive
/-! At length zero the actual independent scalar/exterior Fock
coordinates force the unique empty state. This proves exact
physical dimension one, not just existence of a vacuum. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
open AdS5CFT4.SUSY.DerivativeFermion
set_option backward.isDefEq.respectTransparency true

lemma occCount_zero_iff{N:ℕ}(t:Occ N):occCount t=0↔t=0:=by
  constructor
  · intro h
    ext p
    have E:t p≤occCount t:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ p)
    rw [h] at E
    exact Nat.eq_zero_of_le_zero E
  · rintro rfl;simp [occCount]
lemma ebasis_empty_actual(N:ℕ):ebasis 1 N ∅=1:=by
  rw [ebasis,ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti ℂ 0 _=1
  exact ExteriorAlgebra.ιMulti_zero_apply _
lemma mixCoord_injective{N:ℕ}{u v:Mix N}(h:∀t s,mixCoord t s u=mixCoord t s v):u=v:=by
  apply Finsupp.ext
  intro t
  apply (ebasis 1 N).repr.injective
  apply Finsupp.ext
  intro s
  exact h t s
lemma vacuum_coord{N:ℕ}(t:Occ N)(s:Finset (Ix 1 N)):
    mixCoord t s (noZ (1:F N))=if t=0∧s=∅ then 1 else 0:=by
  rw [←ebasis_empty_actual N]
  exact mixCoord_basis t 0 s ∅

theorem actual_length_zero_unique{N:ℕ}(v:Mix N)(h:v∈lengthCut N 0):
    v=mixCoord 0 ∅ v • noZ (1:F N):=by
  have H:=lengthCut_mem.mp h
  simp only [Nat.cast_zero,zero_smul] at H
  apply mixCoord_injective
  intro t s
  rw [map_smul,smul_eq_mul,vacuum_coord]
  by_cases E:t=0∧s=∅
  · rcases E with ⟨rfl,rfl⟩;simp
  · have J:=actual_length_coord v t s
    rw [H,map_zero] at J
    have K:occCount t+s.card≠0:=by
      intro K
      have Ht:occCount t=0:=by omega
      have Hs:s.card=0:=by omega
      exact E ⟨(occCount_zero_iff t).mp Ht,Finset.card_eq_zero.mp Hs⟩
    rw [(mul_eq_zero.mp J.symm).resolve_left (Nat.cast_ne_zero.mpr K),if_neg E,mul_zero]

def vacuumCut(N:ℕ):physicalCut N 0:=⟨noZ 1,vacuum_physical N⟩
def vacuumLinear(N:ℕ):physicalCut N 0→ₗ[ℂ]ℂ:=(mixCoord 0 ∅).comp (physicalCut N 0).subtype
theorem vacuumLinear_bijective(N:ℕ):Function.Bijective (vacuumLinear N):=by
  constructor
  · intro u v E
    apply Subtype.ext
    have U:=actual_length_zero_unique (u:Mix N) (show (u:Mix N)∈lengthCut N 0 from u.property.1)
    have V:=actual_length_zero_unique (v:Mix N) (show (v:Mix N)∈lengthCut N 0 from v.property.1)
    change mixCoord 0 ∅ (u:Mix N)=mixCoord 0 ∅ (v:Mix N) at E
    exact U.trans ((congrArg (fun c:ℂ=>c • noZ (1:F N)) E).trans V.symm)
  · intro z
    refine ⟨z • vacuumCut N,?_⟩
    rw [map_smul,smul_eq_mul]
    change z*mixCoord 0 ∅ (noZ (1:F N))=z
    rw [vacuum_coord,if_pos ⟨rfl,rfl⟩,mul_one]
theorem actual_dim0_one(N:ℕ):physicalDim N 0=1:=by
  change Module.finrank ℂ (physicalCut N 0)=1
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective (vacuumLinear N) (vacuumLinear_bijective N))]
  simp
theorem actual_parity_vacuum{N:ℕ}(v:Mix N)(h:v∈lengthCut N 0):mixedParity N v=v:=by
  have E:=actual_length_zero_unique v h
  have J:mixedParity N (noZ (1:F N))=noZ (1:F N):=by
    rw [←ebasis_empty_actual N]
    change mixedParity N (Finsupp.single 0 (ebasis 1 N ∅))=Finsupp.single 0 (ebasis 1 N ∅)
    rw [actual_parity_number_basis]
    simp
  conv_lhs=>rw [E,map_smul,J]
  exact E.symm

#print axioms actual_length_zero_unique
#print axioms actual_dim0_one
#print axioms actual_parity_vacuum
end AdS5CFT4.SUSY.CompactMixed
