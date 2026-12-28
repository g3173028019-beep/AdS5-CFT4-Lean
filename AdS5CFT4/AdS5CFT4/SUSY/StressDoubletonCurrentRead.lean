import AdS5CFT4.SUSY.StressDoubletonCurrent
/-! Nonzero primary and nonzero translation direction measured by
literal two-site Fock coordinates. The fermion pair coefficient
cannot be removed by subtracting a scalar P descendant. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
lemma pair_basis(u v:Occupation):basis u ⊗ₜ[ℂ] basis v=doubleBasis (u,v):=by simp [doubleBasis]
def leftOcc:Occupation:=(aStep 0,leftLabels)
def rightOcc:Occupation:=(bStep 0,rightLabels)
def scalarOcc:Occupation:=(0,labels)
def shiftedOcc:Occupation:=(0,shiftedLabels)
def dyOcc:Occupation:=(bStep 0+aStep 0,shiftedLabels)
def dzOcc:Occupation:=(bStep 0+aStep 0,labels)
lemma left_occ:leftF=ε1 • basis leftOcc:=left_read
lemma right_occ:rightF=ε2 • basis rightOcc:=right_read
lemma z_occ:Z=basis scalarOcc:=rfl
lemma y_occ:Y=(ε1*ε3) • basis shiftedOcc:=shifted_read
lemma dy_occ:DY=(ε1*ε3) • basis dyOcc:=dy_read
lemma dz_occ:DZ=basis dzOcc:=dz_read
lemma different_labels {u v:Occupation}(h:u.2≠v.2):u≠v:=fun E=>h (congrArg Prod.snd E)
lemma left_scalar:leftOcc≠scalarOcc:=different_labels (by decide)
lemma left_shift:leftOcc≠shiftedOcc:=different_labels (by decide)
lemma left_dy:leftOcc≠dyOcc:=different_labels (by decide)
lemma left_dz:leftOcc≠dzOcc:=different_labels (by decide)
lemma left_right:leftOcc≠rightOcc:=different_labels (by decide)
lemma shift_scalar:shiftedOcc≠scalarOcc:=different_labels (by decide)
theorem current_coordinate:
 doubleCoord (leftOcc,rightOcc) currentPrimary= -(ε1*ε2):=by
 rw [actual_primary_combination,left_occ,right_occ,z_occ,y_occ,dy_occ,dz_occ]
 simp only [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,pair_basis,map_add,map_sub,map_smul,doubleCoord_basis]
 simp [Prod.mk.injEq,left_scalar.symm,left_shift.symm,left_dy.symm,left_dz.symm,left_right.symm,mul_comm]
theorem translation_scalar_nonzero:scalarChild≠0:=by
 have H:doubleCoord (shiftedOcc,scalarOcc) scalarChild=ε1*ε3:=by
  rw [true_scalar_child,y_occ,z_occ]
  simp [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,pair_basis, doubleCoord_basis,Prod.mk.injEq,shift_scalar.symm]
 intro h
 rw [h,map_zero] at H
 exact (mul_ne_zero eps_ne.1 eps_ne.2.2) H.symm
theorem physical_current_nonzero:currentPrimary≠0:=by
 intro H
 have E:=current_coordinate
 rw [H,map_zero] at E
 exact (mul_ne_zero eps_ne.1 eps_ne.2.1) (by simpa using E.symm)
theorem physical_positive_norm:0<(doubleGram currentPrimary currentPrimary).re:=
 doubleGram_positive _ physical_current_nonzero
theorem actual_unique(c:ℂ):
 doubleOp (K 0 0) (rawCurrent-c • translationChild)=0↔c=1/2:=
 unique_subtraction c translation_scalar_nonzero
#print axioms current_coordinate
#print axioms physical_positive_norm
#print axioms actual_unique
end AdS5CFT4.SUSY.Singleton.Stress
