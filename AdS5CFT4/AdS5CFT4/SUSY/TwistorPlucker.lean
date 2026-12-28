import AdS5CFT4.SUSY.TwistorMobius
import AdS5CFT4.SUSY.RadialFrame
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Plücker tensor of a real boundary point
A null boundary point in homogeneous six-coordinates gives precisely the
antisymmetric exterior two-tensor of its actual twistor graph columns.
Changing the basis of that plane changes the exterior tensor by the determinant,
the same projective freedom rather than a new physical coordinate. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Plucker
open scoped Matrix
open AdS5CFT4.SUSY.Conformal
open BPS

def eps : Bispinor := !![0,1;-1,0]
@[simp] theorem epsT : eps.transpose= -eps := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps,Matrix.transpose_apply]

theorem two_area (B : Bispinor) : B*eps*B.transpose=B.det • eps := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eps,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.det_fin_two] <;> ring

def biv (U : Matrix T4 S2 ℂ) : TMat := U*eps*U.transpose

theorem biv_basis (U : Matrix T4 S2 ℂ) (B : Bispinor) : biv (U*B)=B.det • biv U := by
  unfold biv
  calc
    _ = U*(B*eps*B.transpose)*U.transpose := by simp [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [two_area,Matrix.mul_smul,Matrix.smul_mul]

theorem biv_transform (G : TMat) (U : Matrix T4 S2 ℂ) : biv (G*U)=G*biv U*G.transpose := by
  simp [biv,Matrix.transpose_mul,Matrix.mul_assoc]

def nullFrame (X : Ambient) : TMat :=
  let B := (Complex.I • sigma X.2.1)*eps
  Matrix.fromBlocks ((X.2.2:ℂ) • eps) B (-B.transpose) ((X.1:ℂ) • eps)

theorem boundary_biv (x : Vec) : nullFrame (boundary x)=biv (graph (sigma x)) := by
  simp only [biv,graph,Matrix.transpose_fromRows]
  rw [Matrix.fromRows_mul,Matrix.fromRows_mul_fromCols]
  simp only [nullFrame,boundary,Matrix.one_mul,Matrix.mul_one,Matrix.transpose_one,
    Complex.ofReal_one,one_smul,Matrix.transpose_mul,Matrix.transpose_smul,epsT,Matrix.neg_mul,neg_neg]
  congr 1
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,two_area,sigma_det]
  simp

/-- Every two-plane action has this global exterior-square matrix identity.
A determinant appears because the two local graph bases generally differ. -/
theorem action_on_boundary_tensor {G : TMat} (hu : pseudoUnitary G) (x : Vec)
    (hl : (lower G (sigma x)).det≠0) :
    G*nullFrame (boundary x)*G.transpose =
      (lower G (sigma x)).det • nullFrame (boundary (minkowskiMap G x)) := by
  rw [boundary_biv,boundary_biv,← biv_transform,← inverse_graph G hl,biv_basis]
  change _ = _ • biv (graph (sigma (coords (mobius G (sigma x)))))
  rw [mobius_minkowski hu x hl]

abbrev ord : T4 ≃ Fin 4 := finSumFinEquiv
def rename : TMat ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ := Matrix.reindexAlgEquiv ℂ ℂ ord

def ix : Fin 4 → T4 := ![.inl 0,.inl 1,.inr 0,.inr 1]
theorem rename_at (M : TMat) (i j : Fin 4) : rename M i j=M (ix i) (ix j) := by
  have hi (k : Fin 4) : ord.symm k=ix k := by fin_cases k <;> rfl
  change M (ord.symm i) (ord.symm j)=_; rw [hi,hi]

theorem rename_transpose (M : TMat) : rename M.transpose = (rename M).transpose := rfl
theorem rename_adjoint (M : TMat) : rename Mᴴ = (rename M)ᴴ := rfl

theorem frame_plain_transpose : unitFrame.transpose=unitFrame := by
  simp [unitFrame,changeBasis,Matrix.transpose_smul,Matrix.fromBlocks_transpose]

theorem frame_scalar : halfScale*halfScale=(1/2:ℂ) := by
  have h : ((Real.sqrt 2:ℝ):ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  unfold halfScale; linear_combination h/4

def compactBiv (M : TMat) := rename (unitFrame*M*unitFrame.transpose)
def compactElement (G : TMat) := rename (unitFrame*G*unitFrame)

theorem compact_biv_covariance (G M : TMat) :
    compactBiv (G*M*G.transpose) =
      compactElement G*compactBiv M*(compactElement G).transpose := by
  simp only [compactBiv,compactElement,frame_plain_transpose,← rename_transpose,Matrix.transpose_mul,
    ← map_mul,frame_plain_transpose,Matrix.mul_assoc,← Matrix.mul_assoc unitFrame unitFrame,
    frame_square,Matrix.one_mul]

theorem compact_biv_scale (c : ℂ) (M : TMat) : compactBiv (c • M)=c • compactBiv M := by
  simp [compactBiv,Matrix.mul_smul,Matrix.smul_mul]

#print axioms action_on_boundary_tensor
#print axioms compact_biv_covariance
end AdS5CFT4.SUSY.Super.Plucker
