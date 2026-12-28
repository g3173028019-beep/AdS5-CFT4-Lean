import AdS5CFT4.SUSY.FullMixedFlavorAction
/-! Reuse the already checked actual graded flavor action on
normalized creators and annihilators; the additional generic
graded product derivation is used by the quartic covariance
of arbitrary densities, not merely invariant densities. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix)
open scoped Classical BigOperators

abbrev legSign {K L:ℕ} (a b c:Label K L) : ℂ := flavorSign a b c

def superComm {K L N:ℕ} (A B:Op K L N) (s:ℂ) : Op K L N :=
  A*B-s • (B*A)

lemma legSign_square {K L:ℕ} (a b c:Label K L) : legSign a b c*legSign a b c=1 :=
  flavorSign_square a b c

lemma superComm_mul {K L N:ℕ} (A B C:Op K L N) (s t:ℂ) :
    superComm A (B*C) (s*t)=superComm A B s*C+s • (B*superComm A C t) := by
  apply LinearMap.ext
  intro w
  simp only [superComm,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,map_sub,map_smul,smul_sub,smul_smul]
  abel

theorem flavor_leg_create {K L N:ℕ} (a b c:Label K L) (r:Ix N) :
    superComm (flavorE a b) (create (c,r)) (legSign a b c)=if b=c then create (a,r) else 0 :=
  global_create a b c r

theorem flavor_leg_remove {K L N:ℕ} (a b c:Label K L) (r:Ix N) :
    superComm (flavorE a b) (remove (c,r)) (legSign a b c)=
      -(legSign a b c) • (if c=a then remove (b,r) else 0) := by
  by_cases H:a=c
  · simpa only [if_pos H,if_pos H.symm,superComm,legSign] using global_remove a b c r
  · simpa only [if_neg H,if_neg (Ne.symm H),superComm,legSign] using global_remove a b c r

#print axioms flavor_leg_create
#print axioms flavor_leg_remove
#print axioms superComm_mul
end AdS5CFT4.SUSY.FullMixed
