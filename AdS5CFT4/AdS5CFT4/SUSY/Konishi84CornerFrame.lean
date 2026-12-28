import AdS5CFT4.SUSY.Konishi84Auxiliary
import AdS5CFT4.SUSY.LongGapMatrix
/-! Explicit R-frame relation for the selected two N=1 embeddings.
The original N=1 odd flavor is conventionally e0; flipTwo sends
its actual fundamental index to −e1. An additional determinant-one
R permutation fixes e0 and maps e1→e3, exactly the distinct
extreme flavor slots of the two checked radial compact corners.
The physical identification of superspace components with radial
charges (and their normalization) remains a separate input. -/
noncomputable section
namespace AdS5CFT4.SUSY.Konishi84
open AdS5CFT4.SUSY AdS5CFT4.SUSY.Scalar
open Matrix
open scoped Matrix
def cornerRelabel:FourByFour:=!![1,0,0,0;0,0,0,1;0,0,-1,0;0,1,0,0]
theorem cornerRelabel_unitary:cornerRelabel∈Matrix.unitaryGroup (Fin 4) ℂ:=by
 apply Matrix.mem_unitaryGroup_iff.mpr
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [cornerRelabel,Matrix.mul_apply,Matrix.conjTranspose_apply,
   Fin.sum_univ_four,Matrix.one_apply]
theorem cornerRelabel_det:cornerRelabel.det=1:=by
 rw [Matrix.det_succ_row_zero]
 norm_num [cornerRelabel,Matrix.det_fin_three,Fin.sum_univ_four,Fin.succAbove]
theorem cornerRelabel_SU4:cornerRelabel∈Matrix.specialUnitaryGroup (Fin 4) ℂ:=
 Matrix.mem_specialUnitaryGroup_iff.mpr ⟨cornerRelabel_unitary,cornerRelabel_det⟩
theorem flipTwo_flavor:flipTwo *ᵥ rBasis 0= -rBasis 1:=by
 ext i;fin_cases i <;>norm_num [flipTwo,rBasis,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.single_apply]
theorem corner_original:cornerRelabel *ᵥ rBasis 0=rBasis 0:=by
 ext i;fin_cases i <;>norm_num [cornerRelabel,rBasis,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.single_apply]
theorem corner_rotated: (cornerRelabel*flipTwo) *ᵥ rBasis 0= -rBasis 3:=by
 rw [←Matrix.mulVec_mulVec,flipTwo_flavor,Matrix.mulVec_neg]
 congr 1
 ext i;fin_cases i <;>norm_num [cornerRelabel,rBasis,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.single_apply]
theorem radial_flavor_slots(i:Fin 2):
 AdS5CFT4.SUSY.Super.BPS.fs (AdS5CFT4.SUSY.Super.Gap.root false i)=Sum.inr (3:Fin 4)∧
 AdS5CFT4.SUSY.Super.BPS.fs (AdS5CFT4.SUSY.Super.Gap.root true i)=Sum.inr (0:Fin 4):=by
 constructor <;>rfl
#print axioms cornerRelabel_SU4
#print axioms flipTwo_flavor
#print axioms corner_rotated
#print axioms radial_flavor_slots
end AdS5CFT4.SUSY.Konishi84
