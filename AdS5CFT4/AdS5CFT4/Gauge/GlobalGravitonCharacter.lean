import AdS5CFT4.Gauge.GlobalMaxwellCharacter
/-! Global AdS5 graviton's three KI radiative towers (ℓ≥2) and
stress-tensor conformal character. The boundary S³ scalar/vector/
tensor harmonic representations are standard angular inputs:
(ℓ/2,ℓ/2), ((ℓ+1)/2,(ℓ−1)/2) and exchange,
((ℓ+2)/2,(ℓ−2)/2) and exchange. The latter two give factors
2ℓ(ℓ+2) and 2(ℓ−1)(ℓ+3), respectively. These harmonics are
not the internal S⁵ graviton KK modes. ℓ=0,1 are non-radiating
gravitational modes in the pure AdS KI setup (Ishibashi–Wald
hep-th/0402184v4 Appendix). At E=4+j the three towers' exact
level constraints, angular multiplicity and null conservation
descendant subtraction are matched, with the same selected
log-free scalar branch as the physical reduced radial problem. -/
namespace AdS5CFT4.Gauge.GlobalGraviton
open Finset
open scoped BigOperators

def scalarEnergy(l n:ℕ):ℕ:=l+2+2*n
def vectorEnergy(l n:ℕ):ℕ:=l+3+2*n
def tensorEnergy(l n:ℕ):ℕ:=l+4+2*n
def scalarDim(l:ℕ):ℕ:=(l+1)^2
def vectorDim(l:ℕ):ℕ:=if l≥2 then 2*l*(l+2) else 0
def tensorDim(l:ℕ):ℕ:=2*(l-1)*(l+3)
def topDim(j:ℕ):ℕ:=scalarDim (j+2)+vectorDim (j+1)+tensorDim j
def towerDim(j:ℕ):ℕ:=∑n∈range (j/2+1),topDim (j-2*n)
def stressCharacter(j:ℕ):ℕ:=9*(j+3).choose 3-4*(j+2).choose 3

theorem radiative_scalar_levels(j l n:ℕ)(hl:2≤l):
    scalarEnergy l n=4+j↔n≤j/2∧l=j+2-2*n:=by unfold scalarEnergy;omega
theorem radiative_vector_levels(j l n:ℕ)(hl:2≤l):
    vectorEnergy l n=4+j↔n≤j/2∧l=j+1-2*n:=by unfold vectorEnergy;omega
theorem radiative_tensor_levels(j l n:ℕ)(hl:2≤l):
    tensorEnergy l n=4+j↔n≤j/2∧l=j-2*n:=by unfold tensorEnergy;omega
theorem absent_nonradiating_modes:
    vectorDim 0=0∧vectorDim 1=0∧tensorDim 0=0∧tensorDim 1=0:=by decide

theorem actual_top (j:ℕ):(topDim j:ℚ)=5*(j:ℚ)^2+18*j+9:=by
  cases j with
  | zero=>norm_num [topDim,scalarDim,vectorDim,tensorDim]
  | succ j=>
    have h:2≤j+1+1:=by omega
    unfold topDim scalarDim vectorDim tensorDim
    rw [if_pos h]
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    push_cast
    ring
theorem actual_tower_recurrence (j:ℕ):towerDim (j+2)=topDim (j+2)+towerDim j:=by
  unfold towerDim
  rw [show (j+2)/2+1=j/2+1+1 by omega,sum_range_succ']
  rw [show j+2-2*0=j+2 by omega,add_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  congr 1
  omega

open AdS5CFT4.Gauge.GlobalMaxwell (choose3_eval predecessor_choose3)
theorem actual_character (j:ℕ):(stressCharacter j:ℚ)=((j:ℚ)+1)*(j+2)*(5*j+27)/6:=by
  have S:4*(j+2).choose 3≤9*(j+3).choose 3:=by
    have H:4*((j+2).choose 3:ℚ)≤9*((j+3).choose 3:ℚ):=by
      rw [predecessor_choose3,choose3_eval]
      nlinarith [show (0:ℚ)≤(j:ℚ) by positivity,
        show 0≤((j:ℚ)+1)*((j:ℚ)+2) by positivity]
    exact_mod_cast H
  unfold stressCharacter
  rw [Nat.cast_sub S]
  push_cast
  rw [choose3_eval,predecessor_choose3]
  ring
theorem actual_character_recurrence(j:ℕ):stressCharacter (j+2)=topDim (j+2)+stressCharacter j:=by
  have H:((stressCharacter (j+2):ℕ):ℚ)=((topDim (j+2)+stressCharacter j:ℕ):ℚ):=by
    push_cast
    rw [actual_character,actual_character,actual_top]
    push_cast;ring
  exact_mod_cast H
theorem actual_stress_dictionary(j:ℕ):towerDim j=stressCharacter j:=by
  induction j using Nat.twoStepInduction with
  | zero=>decide
  | one=>decide
  | more j hj hj1=>rw [actual_tower_recurrence,actual_character_recurrence,hj]
theorem first_levels:towerDim 0=9∧towerDim 1=32∧towerDim 2=74∧towerDim 3=140:=by decide
#print axioms actual_top
#print axioms actual_character
#print axioms actual_stress_dictionary
end AdS5CFT4.Gauge.GlobalGraviton
