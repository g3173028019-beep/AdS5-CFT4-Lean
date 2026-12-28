import AdS5CFT4.Perturbative.BetaFiniteColor

/-! # The absent color singlet in the actual SU(N) cubic contraction

Both internal color coordinates of the q-commutator couple to the trace
oscillator if q≠1. The physical adjoint contraction is its orthogonal
projection to traceless color on both legs. This projection is the
rank-one subtraction I-│I⟩⟨I│/N in the literal matrix-entry coordinates.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix
open AdjointBox (M K)
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
variable {N : ℕ}
abbrev V (N : ℕ) := Fin N × Fin N → ℂ

def vec (X : M N) : V N := fun ij=>X ij.1 ij.2
def d (N : ℕ) : V N := vec (1 : M N)
def center (N : ℕ) : K N := (1/(N:ℂ)) • Matrix.vecMulVec (d N) (d N)
def proj (N : ℕ) : K N := 1-center N

theorem star_d (N : ℕ) : star (d N)=d N := by
  funext ij
  obtain ⟨i,j⟩:=ij
  by_cases e : i=j <;> simp [d,vec,Matrix.one_apply,e]

theorem center_dot (X : M N) : d N ⬝ᵥ vec X=X.trace := by
  simp [d,vec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,Matrix.trace,Matrix.diag_apply]

theorem d_norm (N : ℕ) : d N ⬝ᵥ d N=(N:ℂ) := by
  exact (center_dot (1:M N)).trans (by simp)

theorem center_dagger (N : ℕ) : (center N)ᴴ=center N := by
  simp [center,Matrix.conjTranspose_smul,star_d]

theorem center_square (hN : 0<N) : center N*center N=center N := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  simp only [center,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,d_norm,
    Matrix.vecMulVec_smul,smul_smul]
  congr 1
  rw [div_mul_cancel₀ _ hn,mul_one]

theorem proj_dagger (N : ℕ) : (proj N)ᴴ=proj N := by simp [proj,center_dagger]

theorem proj_square (hN : 0<N) : proj N*proj N=proj N := by
  simp [proj,sub_mul,mul_sub,center_square hN]

theorem actual_center_action (X : M N) :
    center N *ᵥ vec X = (X.trace/(N:ℂ)) • d N := by
  ext ij
  simp [center,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,center_dot,smul_eq_mul,
    div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem actual_proj_matrix (X : M N) (i j : Fin N) :
    (proj N *ᵥ vec X) (i,j) = (X-(X.trace/(N:ℂ)) • (1:M N)) i j := by
  simp [proj,Matrix.sub_mulVec,actual_center_action,d,vec]

theorem Q_center_vec (q : ℂ) (A : M N) : Q q A *ᵥ d N = (1-q) • vec A := by
  funext ij
  obtain ⟨i,j⟩ := ij
  change (Q q A *ᵥ (fun ij => (1:M N) ij.1 ij.2)) (i,j) = (1-q)*A i j
  simpa [sub_mul] using actual_Q q A (1:M N) i j

theorem center_Q_center (q : ℂ) (A : M N) (hA : A.trace=0) :
    center N * Q q A * center N = 0 := by
  have H : Q q A*center N=(1/(N:ℂ)) • Matrix.vecMulVec ((1-q) • vec A) (d N) := by
    rw [center,Matrix.mul_smul,Matrix.mul_vecMulVec,Q_center_vec]
  rw [Matrix.mul_assoc,H,Matrix.mul_smul,Matrix.mul_vecMulVec,Matrix.mulVec_smul,
    actual_center_action,hA]
  simp

#print axioms actual_proj_matrix
#print axioms center_Q_center
end AdS5CFT4.Perturbative.BetaFinite
