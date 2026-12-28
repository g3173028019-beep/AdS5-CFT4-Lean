import AdS5CFT4.Gauge.GlobalMaxwellCharacter
/-! Selected positive-energy global AdS5 Dirac character from
the two regular radial towers. A standard unit S³ spin harmonic
of either sign κ=±(ℓ+3/2) has representation
((ℓ+1)/2,ℓ/2) or its exchange and dimension (ℓ+1)(ℓ+2).
At Δ=7/2+j every ℓ=0..j appears exactly once, with the sign
fixed by parity of j−ℓ and radial number floor((j−ℓ)/2).
Independently a single long Weyl primary has two components
and no translation-null quotient, giving 2 binom(j+3,3).
This is a particle sector; do not double count charge conjugates. -/
namespace AdS5CFT4.Gauge.GlobalDirac
open Finset
open scoped BigOperators
def level(neg:Bool)(l n:ℕ):ℕ:=l+2*n+(if neg then 1 else 0)
def angularDim(l:ℕ):ℕ:=(l+1)*(l+2)
def levelDim(j:ℕ):ℕ:=∑l∈range (j+1),angularDim l
def weylCharacter(j:ℕ):ℕ:=2*(j+3).choose 3
theorem actual_levels(j l:ℕ)(hl:l≤j):
    level (decide ((j-l)%2=1)) l ((j-l)/2)=j:=by
  unfold level
  by_cases h:(j-l)%2=1
  · simp [h];omega
  · simp [h];omega
theorem unique_level(j l n:ℕ)(neg:Bool)(h:level neg l n=j):
    l≤j∧n=(j-l)/2∧neg=decide ((j-l)%2=1):=by
  cases neg <;>simp [level] at h ⊢ <;>omega
theorem actual_level_sum(j:ℕ):levelDim (j+1)=levelDim j+angularDim (j+1):=by
  unfold levelDim
  rw [show j+1+1=j+1+1 by omega,sum_range_succ]
open AdS5CFT4.Gauge.GlobalMaxwell (choose3_eval)
theorem actual_character_rec(j:ℕ):weylCharacter (j+1)=weylCharacter j+angularDim (j+1):=by
  have E:((weylCharacter (j+1):ℕ):ℚ)=((weylCharacter j+angularDim (j+1):ℕ):ℚ):=by
    unfold weylCharacter angularDim
    push_cast
    rw [choose3_eval,choose3_eval]
    push_cast;ring
  exact_mod_cast E
theorem actual_weyl_dictionary(j:ℕ):levelDim j=weylCharacter j:=by
  induction j with
  | zero=>decide
  | succ j ih=>rw [actual_level_sum,actual_character_rec,ih]
theorem first_levels:levelDim 0=2∧levelDim 1=8∧levelDim 2=20∧levelDim 3=40:=by decide
#print axioms actual_levels
#print axioms unique_level
#print axioms actual_weyl_dictionary
end AdS5CFT4.Gauge.GlobalDirac
