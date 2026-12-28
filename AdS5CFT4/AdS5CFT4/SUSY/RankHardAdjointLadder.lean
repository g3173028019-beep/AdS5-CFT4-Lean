import AdS5CFT4.SUSY.RankHardSpinDot
import AdS5CFT4.Localization.N1StarFuzzyMass
/-! Actual kk-block adjoint fuzzy harmonics, independently proved
complete in the N=1* analysis using the same universal SU2 matrices.
Only the colour representation is reused, not the old physical mass.
Complete hard doublet spin coupling uses the literal orbital action. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex BigOperators
open AdS5CFT4.Localization.RankJumpNahm (E F Z adjF comm)
open AdS5CFT4.Localization.N1StarFuzzyAlgebra
open AdS5CFT4.Localization.N1StarFuzzyBasis
lemma down_adjoint{k:ℕ}(A B:Mat k):trace ((down A)ᴴ*B)=trace (Aᴴ*up B):=by
 change trace ((comm (F k) A)ᴴ*B)=trace (Aᴴ*comm (E k) B)
 unfold AdS5CFT4.Localization.RankJumpNahm.comm
 rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,adjF]
 simp only [sub_mul,mul_sub,trace_sub]
 rw [Matrix.trace_mul_cycle (E k) Aᴴ B,Matrix.trace_mul_cycle B (E k) Aᴴ,Matrix.mul_assoc Aᴴ (E k) B,Matrix.mul_assoc Aᴴ B (E k)]
theorem terminal_down(k l:ℕ):down (ladder k l (2*l))=0:=by
 have H:=down_adjoint (ladder k l (2*l)) (down (ladder k l (2*l)))
 have U:up (down (ladder k l (2*l)))=0:=by
  change up (ladder k l (2*l+1))=0
  rw [ladder_raise]
  push_cast
  simp
 rw [U,mul_zero,trace_zero] at H
 have Q:((AdS5CFT4.Moduli.frobeniusSq (down (ladder k l (2*l))):ℝ):ℂ)=0:=by
  rw [←AdS5CFT4.Moduli.trace_adjoint_mul_self,H]
 exact (AdS5CFT4.Moduli.frobeniusSq_eq_zero _).mp (Complex.ofReal_eq_zero.mp Q)
def actualDot(k:ℕ):Op (Mat k×Mat k):=spinDot up down weight
def actualMass(k:ℕ):Op (Mat k×Mat k):=hardMass up down weight
theorem actual_adj_mass_formula(k:ℕ)(x:Mat k×Mat k):
 actualMass k x=(physicalLap x.1,physicalLap x.2)-(2:ℂ)•actualDot k x:=by
 simp [actualMass,hardMass,doubleOrbital,actualDot,orbital,lap,actual_laplacian]
def middleHi(k l r:ℕ):Mat k×Mat k:=(ladder k l (r+1),(r+1:ℂ)•ladder k l r)
def middleLo(k l r:ℕ):Mat k×Mat k:=(ladder k l (r+1),((r:ℂ)-2*l)•ladder k l r)
def topHi(k l:ℕ):Mat k×Mat k:=(ladder k l 0,0)
def bottomHi(k l:ℕ):Mat k×Mat k:=(0,ladder k l (2*l))
theorem top_dot(k l:ℕ):actualDot k (topHi k l)=(l:ℂ)•topHi k l:=by
 apply Prod.ext <;>simp [actualDot,spinDot,topHi,ladder,highest_weight,highest_up]
theorem bottom_dot(k l:ℕ):actualDot k (bottomHi k l)=(l:ℂ)•bottomHi k l:=by
 apply Prod.ext <;>simp [actualDot,spinDot,bottomHi,terminal_down,ladder_weight] <;>module
theorem middle_high_dot(k l r:ℕ):actualDot k (middleHi k l r)=(l:ℂ)•middleHi k l r:=by
 apply Prod.ext <;>simp [actualDot,spinDot,middleHi,ladder_weight,ladder_raise,map_smul,smul_smul,
  show down (ladder k l r)=ladder k l (r+1) from rfl] <;>module
theorem middle_low_dot(k l r:ℕ):actualDot k (middleLo k l r)=(-(l:ℂ)-1)•middleLo k l r:=by
 apply Prod.ext <;>simp [actualDot,spinDot,middleLo,ladder_weight,ladder_raise,map_smul,smul_smul,
  show down (ladder k l r)=ladder k l (r+1) from rfl] <;>module
theorem middle_inverse(k l r:ℕ):
 middleHi k l r-middleLo k l r=(0,(2*(l:ℂ)+1)•ladder k l r) ∧
 (2*(l:ℂ)-r)•middleHi k l r+(r+1:ℂ)•middleLo k l r=
    ((2*(l:ℂ)+1)•ladder k l (r+1),0):=by
 constructor <;>apply Prod.ext <;>simp [middleHi,middleLo,smul_smul] <;>module
theorem adj_high_mass(k l r:ℕ):
 actualMass k (middleHi k l r)=((l:ℂ)*(l-1))•middleHi k l r:=
 mass_eigen up down weight weight_up weight_down up_down _ _ (middle_high_dot k l r)
theorem adj_low_mass(k l r:ℕ):
 actualMass k (middleLo k l r)=(((l:ℂ)+1)*(l+2))•middleLo k l r:=by
 have H:=mass_eigen up down weight weight_up weight_down up_down _ _ (middle_low_dot k l r)
 change actualMass k (middleLo k l r)=_ at H
 rw [H]
 congr 1
 ring
#print axioms terminal_down
#print axioms middle_high_dot
#print axioms middle_low_dot
#print axioms middle_inverse
#print axioms adj_high_mass
#print axioms adj_low_mass
end AdS5CFT4.SUSY.RankHard
