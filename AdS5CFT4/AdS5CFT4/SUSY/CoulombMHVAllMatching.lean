import AdS5CFT4.SUSY.CoulombMHVAllKinematics
import Mathlib.GroupTheory.Perm.Finite
/-! The actual sum of positive-helicity squared bracket pairings
is nonzero at every selected regular even multiplicity. Enumerate
pairings by permutations (each matching appears with the usual
common positive multiplicity), so positivity has no sign ambiguity. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset
open scoped BigOperators
def matching (q:ℕ)(σ:Equiv.Perm (Pos q)):ℂ:=
    ∏i:Fin q,(bracket (V q) (pos q (σ (i,0))) (pos q (σ (i,1))))^2
def matchingCount (q:ℕ)(σ:Equiv.Perm (Pos q)):ℕ:=
    ∏i:Fin q,if (σ (i,0)).2=(σ (i,1)).2 then 0 else 1
def allMatching (q:ℕ):ℂ:=∑σ:Equiv.Perm (Pos q),matching q σ

lemma bracket_squared (q:ℕ)(x y:Pos q):
    (bracket (V q) (pos q x) (pos q y))^2=(if x.2=y.2 then 0 else 1):=by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  fin_cases a <;>fin_cases b <;>norm_num [bracket,e]
lemma matching_read (q:ℕ)(σ:Equiv.Perm (Pos q)):
    matching q σ=(matchingCount q σ:ℂ):=by
  unfold matching matchingCount
  push_cast
  apply prod_congr rfl
  intro i _
  rw [bracket_squared]

theorem count_nonzero (q:ℕ):
    0<∑σ:Equiv.Perm (Pos q),matchingCount q σ :=by
  have E:matchingCount q 1=1:=by simp [matchingCount]
  have H:matchingCount q 1≤∑σ:Equiv.Perm (Pos q),matchingCount q σ:=
    single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ _)
  omega

theorem all_matching_nonzero (q:ℕ):allMatching q≠0:=by
  unfold allMatching
  simp_rw [matching_read]
  rw [←Nat.cast_sum]
  exact_mod_cast (Nat.ne_of_gt (count_nonzero q))

theorem actual_coefficient_read (q:ℕ)(A:ℂ)
    (H:A*(bracket (U q) (neg q 0) (neg q 1))^2*allMatching q=0):A=0:=by
  rw [negative_minor,one_pow,mul_one] at H
  exact (mul_eq_zero.mp H).resolve_right (all_matching_nonzero q)

#print axioms all_matching_nonzero
#print axioms actual_coefficient_read
end AdS5CFT4.SUSY.Ward.CoulombAll
