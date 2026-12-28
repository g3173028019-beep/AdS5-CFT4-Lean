import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Actual matrix realization of the GL embedding in KW §3.1:
Spin(4)=SU(2)_l×SU(2)_r → SU(4)_R by the block diagonal map.
For the six internal scalar components realized as an antisymmetric
rank-two tensor, the off-diagonal 2×2 block transforms as the
bispinor (2,2), and the two skew diagonal blocks as singlets.
The same six components are not physical extra dimensions before
the twist. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.KapustinWitten
abbrev TwoMat:=Matrix (Fin 2) (Fin 2) ℂ
abbrev FourMat:=Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

def singletEps:TwoMat:=!![0,1;-1,0]
def special2 (A:TwoMat):Prop:=Aᴴ*A=1 ∧ A.det=1
def spinR (L R:TwoMat):FourMat:=Matrix.fromBlocks L 0 0 R
theorem spinR_multiply (L M R S:TwoMat):
 spinR L R*spinR M S=spinR (L*M) (R*S):=by
 simp [spinR,Matrix.fromBlocks_multiply]
theorem spinR_special (L R:TwoMat)(hl:special2 L)(hr:special2 R):
 (spinR L R)ᴴ*spinR L R=1 ∧ (spinR L R).det=1:=by
 constructor
 · rw [spinR,Matrix.fromBlocks_conjTranspose]
   simp [Matrix.fromBlocks_multiply,hl.1,hr.1,Matrix.fromBlocks_one]
 · unfold spinR
   rw [Matrix.det_fromBlocks_zero₂₁,hl.2,hr.2,one_mul]

theorem epsilon_covariance (L:TwoMat):L*singletEps*Lᵀ=L.det • singletEps:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 simp [singletEps,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two] <;>ring
def polar (s t:ℂ)(Z:TwoMat):FourMat:=
 Matrix.fromBlocks (s • singletEps) Z (-Zᵀ) (t • singletEps)
theorem polar_transform (L R Z:TwoMat)(s t:ℂ):
 spinR L R*polar s t Z*(spinR L R)ᵀ=
 polar (L.det*s) (R.det*t) (L*Z*Rᵀ):=by
 unfold spinR polar
 simp only [Matrix.fromBlocks_transpose,Matrix.transpose_zero,Matrix.fromBlocks_multiply,
   Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,neg_zero,smul_zero,Matrix.mul_smul,Matrix.smul_mul,
   Matrix.mul_neg,Matrix.neg_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
   epsilon_covariance,smul_smul]
 rw [mul_comm s L.det,mul_comm t R.det]
 simp [mul_assoc]
theorem polar_spin4 (L R Z:TwoMat)(s t:ℂ)(hl:special2 L)(hr:special2 R):
 spinR L R*polar s t Z*(spinR L R)ᵀ=polar s t (L*Z*Rᵀ):=by
 rw [polar_transform,hl.2,hr.2,one_mul,one_mul]

def phaseR (a:ℂ):FourMat:=spinR (a • (1:TwoMat)) (a⁻¹ • (1:TwoMat))
theorem scalar_charges (a s t:ℂ)(Z:TwoMat)(ha:a≠0):
 phaseR a*polar s t Z*(phaseR a)ᵀ=polar (a^2*s) ((a⁻¹)^2*t) Z:=by
 unfold phaseR
 rw [polar_transform]
 simp [Matrix.det_smul,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
   Fintype.card_fin,ha]
#print axioms spinR_special
#print axioms polar_spin4
#print axioms scalar_charges
end AdS5CFT4.SUSY.KapustinWitten
