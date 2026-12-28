import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! Global massless-vector single-particle character in the two
explicit radial towers. Angular spectrum inputs are the standard
scalar representation (ℓ/2,ℓ/2) and coexact representations
((ℓ+1)/2,(ℓ−1)/2) plus its exchange for ℓ≥1. Their dimensions
are (ℓ+1)² and 2ℓ(ℓ+2). We count these towers, not a proof that
an arbitrary distributional gauge class decomposes into them.

At E=3+j, longitudinal ℓ=j+1−2n≥1; transverse ℓ=j−2n≥1,
with the ℓ=0 transverse summand assigned exactly zero.
On the independent representation side, four vector primary
components times degree-j symmetric translations, modulo the
single first-level scalar divergence and its descendants.
No interacting finite-N operator completeness is assumed. -/
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Finset
open scoped BigOperators

def longitudinalAngularDim (l:ℕ):ℕ:=(l+1)^2
def transverseAngularDim (l:ℕ):ℕ:=2*l*(l+2)
def longitudinalEnergy(l n:ℕ):ℕ:=l+2+2*n
def transverseEnergy(l n:ℕ):ℕ:=l+3+2*n
def topDim(j:ℕ):ℕ:=longitudinalAngularDim (j+1)+transverseAngularDim j
def towerDim(j:ℕ):ℕ:=∑n∈range (j/2+1),topDim (j-2*n)
def conservedCharacter(j:ℕ):ℕ:=4*(j+3).choose 3-(j+2).choose 3

theorem actual_scalar_levels (j l n:ℕ)(hl:1≤l):
    longitudinalEnergy l n=3+j ↔ n≤j/2∧l=j+1-2*n:=by
  unfold longitudinalEnergy
  omega
theorem actual_vector_levels (j l n:ℕ)(hl:1≤l):
    transverseEnergy l n=3+j ↔ n≤j/2∧l=j-2*n:=by
  unfold transverseEnergy
  omega
theorem zero_spurious_constant:transverseAngularDim 0=0:=rfl
theorem actual_tower_recurrence (j:ℕ):towerDim (j+2)=topDim (j+2)+towerDim j:=by
  unfold towerDim
  rw [show (j+2)/2+1=j/2+1+1 by omega,sum_range_succ']
  rw [show j+2-2*0=j+2 by omega]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  congr 1
  omega

theorem choose3_eval(k:ℕ):((k+3).choose 3:ℚ)=((k:ℚ)+1)*(k+2)*(k+3)/6:=by
  have h:=Nat.ascFactorial_eq_factorial_mul_choose k 3
  have e:=congrArg (fun n:ℕ=>(n:ℚ)) h
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at e
  push_cast at e
  linarith
theorem predecessor_choose3 (j:ℕ):((j+2).choose 3:ℚ)=(j:ℚ)*(j+1)*(j+2)/6:=by
  cases j with
  | zero =>norm_num
  | succ j =>
    rw [show j+1+2=j+3 by omega,choose3_eval]
    push_cast;ring
theorem actual_representation_character (j:ℕ):
    (conservedCharacter j:ℚ)=((j:ℚ)+1)*(j+2)*(j+4)/2:=by
  have S:(j+2).choose 3≤4*(j+3).choose 3:=by
    have H:((j+2).choose 3:ℚ)≤4*((j+3).choose 3:ℚ):=by
      rw [predecessor_choose3,choose3_eval]
      nlinarith [show (0:ℚ)≤(j:ℚ) by positivity,
        show 0≤((j:ℚ)+1)*((j:ℚ)+2) by positivity]
    exact_mod_cast H
  unfold conservedCharacter
  rw [Nat.cast_sub S,Nat.cast_mul,choose3_eval,predecessor_choose3]
  push_cast;ring
theorem actual_character_recurrence(j:ℕ):
    conservedCharacter (j+2)=topDim (j+2)+conservedCharacter j:=by
  have H:((conservedCharacter (j+2):ℕ):ℚ)=((topDim (j+2)+conservedCharacter j:ℕ):ℚ):=by
    push_cast
    rw [actual_representation_character,actual_representation_character]
    unfold topDim longitudinalAngularDim transverseAngularDim
    push_cast;ring
  exact_mod_cast H
theorem actual_dictionary(j:ℕ):towerDim j=conservedCharacter j:=by
  induction j using Nat.twoStepInduction with
  | zero=>decide
  | one=>decide
  | more j hj hj1=>rw [actual_tower_recurrence,actual_character_recurrence,hj]
theorem first_levels:towerDim 0=4∧towerDim 1=15∧towerDim 2=36:=by decide
#print axioms actual_tower_recurrence
#print axioms actual_representation_character
#print axioms actual_dictionary
end AdS5CFT4.Gauge.GlobalMaxwell
