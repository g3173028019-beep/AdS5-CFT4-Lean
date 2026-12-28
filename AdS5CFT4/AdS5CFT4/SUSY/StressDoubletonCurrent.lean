import AdS5CFT4.SUSY.StressDoubletonMixedLetters
/-! Actual two-charge descendant at level one above the free
stress-tensor primary. Remove the true P-translation of the
R-lowered scalar, not an assumed primary coefficient. The
genuine four K equations determine the subtraction 1/2. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
def rawCurrent:DoubleFock:=oddTwo (Qbar 0 2) (oddTwo (Q 0 1) primary)
def scalarChild:DoubleFock:=doubleOp (R 2 1) primary
def translationChild:DoubleFock:=doubleOp (P 0 0) scalarChild
def currentPrimary:DoubleFock:=rawCurrent-(1/2:ℂ) • translationChild
theorem true_raw:
 rawCurrent=DY ⊗ₜ[ℂ] Z+Z ⊗ₜ[ℂ] DY-leftF ⊗ₜ[ℂ] rightF+rightF ⊗ₜ[ℂ] leftF:=by
 unfold rawCurrent primary
 rw [oddTwo_read,Z_even,←leftF,map_add,oddTwo_read,oddTwo_read,left_odd,Z_even,
   actual_same_site,←rightF,TensorProduct.neg_tmul]
 abel
theorem true_scalar_child:scalarChild=Y ⊗ₜ[ℂ] Z+Z ⊗ₜ[ℂ] Y:=by
 rw [scalarChild,primary,evenTwo_read,←Y]
theorem true_translation:
 translationChild=DY ⊗ₜ[ℂ] Z+Y ⊗ₜ[ℂ] DZ+DZ ⊗ₜ[ℂ] Y+Z ⊗ₜ[ℂ] DY:=by
 rw [translationChild,true_scalar_child,map_add,evenTwo_read,evenTwo_read,←DY,←DZ]
 abel
theorem raw_K(i j:Fin 2):
 doubleOp (K i j) rawCurrent=if i=0∧j=0 then scalarChild else 0:=by
 rw [true_raw,true_scalar_child]
 simp only [map_add,map_sub,evenTwo_read,KK_DY,Z_K,KK_left,KK_right,TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,zero_add,sub_zero]
 split <;>simp
theorem translation_K(i j:Fin 2):
 doubleOp (K i j) translationChild=if i=0∧j=0 then (2:ℂ) • scalarChild else 0:=by
 rw [true_translation,true_scalar_child]
 simp only [map_add,evenTwo_read,KK_DY,KK_DZ,KK_Y,Z_K,TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,zero_add]
 split
 · module
 · simp
theorem primary_K(i j:Fin 2):doubleOp (K i j) currentPrimary=0:=by
 rw [currentPrimary,map_sub,map_smul,raw_K,translation_K]
 split
 · rw [smul_smul];norm_num
 · simp
theorem actual_primary_combination:
 currentPrimary=(1/2:ℂ) • (DY ⊗ₜ[ℂ] Z+Z ⊗ₜ[ℂ] DY-DZ ⊗ₜ[ℂ] Y-Y ⊗ₜ[ℂ] DZ)
   -leftF ⊗ₜ[ℂ] rightF+rightF ⊗ₜ[ℂ] leftF:=by
 rw [currentPrimary,true_raw,true_translation]
 let A:DoubleFock:=DY ⊗ₜ[ℂ] Z
 let B:DoubleFock:=Z ⊗ₜ[ℂ] DY
 let C:DoubleFock:=DZ ⊗ₜ[ℂ] Y
 let D:DoubleFock:=Y ⊗ₜ[ℂ] DZ
 let E:DoubleFock:=leftF ⊗ₜ[ℂ] rightF
 let F:DoubleFock:=rightF ⊗ₜ[ℂ] leftF
 change A+B-E+F-(1/2:ℂ) • (A+D+C+B)=(1/2:ℂ) • (A+B-C-D)-E+F
 have half(x:DoubleFock):x=(1/2:ℂ) • x+(1/2:ℂ) • x:=by rw [←add_smul];norm_num
 simp only [smul_add,smul_sub]
 nth_rw 1 [half A]
 nth_rw 1 [half B]
 abel
/-- At this selected scalar-translation direction the K equation
forces the exact descendant subtraction. -/
theorem unique_subtraction(c:ℂ)(h:scalarChild≠0):
 doubleOp (K 0 0) (rawCurrent-c • translationChild)=0↔c=1/2:=by
 rw [map_sub,map_smul,raw_K,translation_K]
 simp only [and_self,if_true]
 rw [smul_smul]
 have E:scalarChild-(c*2) • scalarChild=(1-c*2) • scalarChild:=by
  simpa only [one_smul] using (sub_smul (1:ℂ) (c*2) scalarChild).symm
 rw [E,smul_eq_zero]
 constructor
 · intro H
   have E:=H.resolve_right h
   linear_combination -E/2
 · intro E
   left
   rw [E]
   norm_num
#print axioms true_raw
#print axioms true_translation
#print axioms primary_K
#print axioms unique_subtraction
end AdS5CFT4.SUSY.Singleton.Stress
