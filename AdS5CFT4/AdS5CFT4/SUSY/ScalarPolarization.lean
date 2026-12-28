import AdS5CFT4.SUSY.KleinBivectors
import AdS5CFT4.SUSY.ScalarIsometry
import AdS5CFT4.Protected.S5HighestWeight

/-! # Complex SO(6) sources, Plücker nullity and the distinction between a source and a field
The field obeys the real complementary-conjugate condition, while the auxiliary
polarization is complex and contracts *bilinearly*, not with a Hermitian norm.
The source (1,i,0,0,0,0) lives on the complementary 23 plane, because its scalar
pairing evaluates the physical 01 field Z. Interchanging those planes changes
the charge. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open scoped Matrix
open AdS5CFT4.SUSY.Scalar
open AdS5CFT4.SUSY.ProjectiveSix
open AdS5CFT4.Protected.KK.Polarization (Axis)
open AdS5CFT4.Protected.KK.S5 (polar)
abbrev Source := Axis→ℂ

def dot6 (Y X : Source) : ℂ := ∑ i, Y i*X i
def tensor (Y : Source) : FourByFour :=
  let A := Y 0+Complex.I*Y 1; let Ā := Y 0-Complex.I*Y 1
  let B := Y 2+Complex.I*Y 3; let B' := Y 2-Complex.I*Y 3
  let C := Y 4+Complex.I*Y 5; let C' := Y 4-Complex.I*Y 5
  !![0,A,B,C; -A,0,C',-B'; -B,-C',0,Ā; -C,B',-Ā,0]

theorem tensor_skew (Y : Source) : (tensor Y).transpose= -tensor Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tensor,Matrix.transpose_apply]

theorem tensor_add (Y X : Source) : tensor (Y+X)=tensor Y+tensor X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tensor] <;> ring

theorem tensor_pf (Y : Source) : pf (tensor Y)=dot6 Y Y := by
  simp [tensor,pf,dot6,Fin.sum_univ_succ]
  linear_combination (-((Y 1)^2+(Y 3)^2+(Y 5)^2))*Complex.I_sq

theorem pairing_source (Y X : Source) :
    ProjectiveSix.polar (tensor Y) (tensor X)=2*dot6 Y X := by
  unfold ProjectiveSix.polar
  rw [← tensor_add,tensor_pf,tensor_pf,tensor_pf]
  simp [dot6,Fin.sum_univ_succ]; ring

/-- The null condition on a half-BPS auxiliary SO(6) source is exactly
decomposability of its actual complex SU(4) antisymmetric tensor. -/
theorem source_null_iff (Y : Source) : dot6 Y Y=0 ↔ ∃u v : RVector, tensor Y=blade u v := by
  rw [← tensor_pf]; exact klein_null_iff (tensor_skew Y)

def fieldSix (z : Three) : Source :=
  ![↑(z 0).re,↑(z 0).im,↑(z 1).re,↑(z 1).im,↑(z 2).re,↑(z 2).im]

theorem real_slice (z : Three) : tensor (fieldSix z)=pack z := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [tensor,fieldSix,pack,Complex.star_def,Complex.mul_re,Complex.mul_im]

/-- In the four-spinor description the positive complex source lies on the
complementary plane, since it pairs with the 01 scalar. -/
theorem source_plane : tensor polar=(2:ℂ) • blade (rBasis 2) (rBasis 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [tensor,AdS5CFT4.Protected.KK.S5.polar,blade,rBasis,Pi.single_apply,Complex.I_sq]

theorem selected_field (z : Three) :
    (1/2:ℂ)*ProjectiveSix.polar (tensor polar) (pack z)=z 0 := by
  rw [← real_slice,pairing_source]
  apply Complex.ext <;> simp [dot6,AdS5CFT4.Protected.KK.S5.polar,fieldSix,Fin.sum_univ_succ,
    Complex.mul_re,Complex.mul_im]

#print axioms source_null_iff
#print axioms source_plane
#print axioms selected_field
end AdS5CFT4.SUSY.Polarized
