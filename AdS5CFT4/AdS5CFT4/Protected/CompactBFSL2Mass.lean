import AdS5CFT4.Protected.CompactBFSL2Action

/-! The actual compact constant-τ kinetic matrix is positive in the
internal NS/RR doublet. Its determinant is A². The local RR BF mass
matrix is the inverse of this kinetic matrix times the antisymmetric
Euler coupling. Its squared matrix is −(k/A)², independent of τ;
not a numerical match at several axions. The usual Lorentzian Hodge
square gives the selected physical 2-form mass from this real doublet. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

def kineticMatrix(A:ℝ)(τ:ℍ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![A*(τ.im+τ.re^2/τ.im),-A*τ.re/τ.im;-A*τ.re/τ.im,A/τ.im]
def symplectic:Matrix (Fin 2) (Fin 2) ℝ:=!![0,1;-1,0]
def mixMass(A k:ℝ)(τ:ℍ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![-(k/A)*τ.re/τ.im,(k/A)/τ.im;-(k/A)*(τ.im+τ.re^2/τ.im),(k/A)*τ.re/τ.im]

theorem actual_matrix_norm(A:ℝ)(τ:ℍ)(p q:ℝ):
 ![q,p] ⬝ᵥ (kineticMatrix A τ *ᵥ ![q,p])=A*kinFactor p q τ:=by
 rw [actual_real_kinetic_factor]
 simp [kineticMatrix,dotProduct,mulVec,Fin.sum_univ_two]
 field_simp [τ.im_pos.ne'] <;>ring

theorem actual_kinetic_det(A:ℝ)(τ:ℍ):(kineticMatrix A τ).det=A^2:=by
 rw [Matrix.det_fin_two];simp [kineticMatrix]
 field_simp [τ.im_pos.ne'] <;>ring

theorem actual_matrix_positive(A:ℝ)(hA:0<A)(τ:ℍ)(p q:ℝ)(hn:p≠0∨q≠0):
 0< ![q,p] ⬝ᵥ (kineticMatrix A τ *ᵥ ![q,p]):=by
 rw [actual_matrix_norm]
 exact mul_pos hA (lt_of_le_of_ne (factor_nonnegative τ p q)
   (by intro E;have Z:=(factor_zero τ p q).mp E.symm;exact hn.elim (fun h=>h Z.1) (fun h=>h Z.2)))

theorem actual_mixed_Euler_matrix(A k:ℝ)(hA:A≠0)(τ:ℍ):kineticMatrix A τ*mixMass A k τ=k • symplectic:=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [kineticMatrix,mixMass,symplectic,Matrix.mul_apply,Fin.sum_univ_two] <;>
 field_simp [hA,τ.im_pos.ne'] <;>ring

theorem actual_mass_square(A k:ℝ)(τ:ℍ):mixMass A k τ*mixMass A k τ= -(k/A)^2 • (1:Matrix (Fin 2) (Fin 2) ℝ):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [mixMass,Matrix.mul_apply,Fin.sum_univ_two] <;>
 field_simp [τ.im_pos.ne'] <;>ring

theorem mass_invariant_physical{L G10 α gs:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs)(τ:ℍ):
 mixMass (aB L G10 α*gs) (level L G10 α gs) τ*mixMass (aB L G10 α*gs) (level L G10 α gs) τ=
 -(4/L)^2 • (1:Matrix (Fin 2) (Fin 2) ℝ):=by
 rw [actual_mass_square]
 have E:level L G10 α gs/(aB L G10 α*gs)=4/L:=by
  unfold level;field_simp [(aB_pos hL h10 hα).ne',hg.ne',hL.ne'] <;>ring
 rw [E]
#print axioms actual_matrix_norm
#print axioms actual_kinetic_det
#print axioms actual_mixed_Euler_matrix
#print axioms mass_invariant_physical
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
