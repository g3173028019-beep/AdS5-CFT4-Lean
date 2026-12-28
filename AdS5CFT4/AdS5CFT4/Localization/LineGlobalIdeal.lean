import AdS5CFT4.Localization.LineGlobalComposite
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
/-! # Integer principal ideals of the electric kernel and magnetic image
The electric kernel and magnetic projection of any additive central
line subgroup lift to actual ideals of ℤ (not assumed subspaces of
a field). Euclidean principality fixes positive divisor generators
for positive N. This is the arithmetic input to the converse
classification of maximal mutually local line spectra at composite N.
-/
open ZMod Submodule.IsPrincipal
noncomputable section
namespace AdS5CFT4.Localization.LineGlobalIdeal
abbrev Charge(N:ℕ):=ZMod N×ZMod N
def e (N:ℕ)(x:ℤ):Charge N := ((x:ZMod N),0)
def v (N:ℕ)(x y:ℤ):Charge N := ((x:ZMod N),(y:ZMod N))
def electric {N:ℕ}(S:AddSubgroup (Charge N)):Ideal ℤ where
  carrier:={x | e N x∈S}
  zero_mem':=by simp [e] <;> exact S.zero_mem
  add_mem':=by
    intro a b A B
    have E:=S.add_mem A B
    change e N (a+b)∈S
    simpa [e] using E
  smul_mem':=by
    intro r x X
    have E:=S.zsmul_mem X r
    change e N (r*x)∈S
    simpa [e,zsmul_eq_mul,Int.cast_mul] using E
def magnetic {N:ℕ}(S:AddSubgroup (Charge N)):Ideal ℤ where
  carrier:={y | ∃x:ℤ,v N x y∈S}
  zero_mem':=by exact ⟨0,by simp [v] <;> exact S.zero_mem⟩
  add_mem':=by
    rintro a b ⟨x,X⟩ ⟨y,Y⟩
    refine ⟨x+y,?_⟩
    simpa [v] using S.add_mem X Y
  smul_mem':=by
    rintro r y ⟨x,X⟩
    refine ⟨r*x,?_⟩
    change v N (r*x) (r*y)∈S
    simpa [v,zsmul_eq_mul,Int.cast_mul] using S.zsmul_mem X r
theorem elec_mem {N:ℕ}(S:AddSubgroup (Charge N))(x:ℤ):x∈electric S↔e N x∈S:=Iff.rfl
theorem mag_mem {N:ℕ}(S:AddSubgroup (Charge N))(y:ℤ):y∈magnetic S↔∃x:ℤ,v N x y∈S:=Iff.rfl
theorem elec_N {N:ℕ}(S:AddSubgroup (Charge N)):(N:ℤ)∈electric S:=by
  rw [elec_mem];simp [e] <;> exact S.zero_mem
theorem mag_N {N:ℕ}(S:AddSubgroup (Charge N)):(N:ℤ)∈magnetic S:=by
  rw [mag_mem];exact ⟨0,by simp [v] <;> exact S.zero_mem⟩
theorem principal_nat {N:ℕ}(H:0 < N)(I:Ideal ℤ)(M:(N:ℤ)∈I):
    ∃k:ℕ,0 < k ∧ k∣N ∧ ∀x:ℤ,x∈I↔(k:ℤ)∣x:=by
  let g:=generator I
  have A:(N:ℤ)∣(N:ℤ):=dvd_refl _
  have B:g∣(N:ℤ):=(mem_iff_generator_dvd I).mp M
  have G:g≠0:=by
    intro E;rw [E,zero_dvd_iff] at B
    exact (by exact_mod_cast H.ne' : (N:ℤ)≠0) B
  let k:=g.natAbs
  have K:0 < k:=Int.natAbs_pos.mpr G
  refine ⟨k,K,(Int.dvd_natCast).mp B,?_⟩
  intro x
  rw [mem_iff_generator_dvd I]
  change g∣x↔(g.natAbs:ℤ)∣x
  rcases Int.natAbs_eq g with J|J
  · have E:(g.natAbs:ℤ)=g:=J.symm
    rw [E]
  · have E:(g.natAbs:ℤ)= -g:=by linarith only [J]
    rw [E,Int.neg_dvd]
theorem electric_divisor {N:ℕ}(H:0 < N)(S:AddSubgroup (Charge N)):
    ∃k:ℕ,0 < k ∧ k∣N ∧ ∀x:ℤ,e N x∈S↔(k:ℤ)∣x:=principal_nat H (electric S) (elec_N S)
theorem magnetic_divisor {N:ℕ}(H:0 < N)(S:AddSubgroup (Charge N)):
    ∃k:ℕ,0 < k ∧ k∣N ∧ ∀y:ℤ,(∃x:ℤ,v N x y∈S)↔(k:ℤ)∣y:=principal_nat H (magnetic S) (mag_N S)
#print axioms electric_divisor
#print axioms magnetic_divisor
end AdS5CFT4.Localization.LineGlobalIdeal
