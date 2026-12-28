import AdS5CFT4.SUSY.CompactSU2TraceMatrix

/-! The graded trace normal form generators act on the
original vacuum as the actual H eigenstate seeds. No
abstract new oscillator realization is substituted. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma bb0:bb 0=(1/2:ℂ) • (BC (0,0)-BC (1,1)):=rfl
lemma bb1:bb 1=BC (0,1):=rfl
lemma bb2:bb 2=BC (1,0):=rfl
lemma ff0:ff 0=(1/2:ℂ) • (FC (0,0)-FC (1,1)):=rfl
lemma ff1:ff 1=FC (0,1):=rfl
lemma ff2:ff 2=FC (1,0):=rfl

lemma actual_t_seed:CompactTrace.tOp physicalSix scalarVac=(1/2:ℂ) • seed:=by
  unfold CompactTrace.tOp scalarVac seed top u v w
  change (ff 0*(ff 1*ff 2)) (noZ 1)=_
  rw [ff0,ff1,ff2]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Fin.isValue,
    LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,FC_noZ,mul_one,
    map_sub,map_smul,←X_read]
  rw [show X 2 0 0*(X 2 0 1*X 2 1 0)=X 2 0 1*(X 2 1 0*X 2 0 0) from rotate_x _ _ _ _ _ _,
      show X 2 1 1*(X 2 0 1*X 2 1 0)=X 2 0 1*(X 2 1 0*X 2 1 1) from rotate_x _ _ _ _ _ _]
  simp [mul_sub,map_sub,sub_smul]

lemma actual_v_seed:CompactTrace.vOp physicalSix scalarVac=V 2:=by
  unfold CompactTrace.vOp scalarVac V
  change (bb 0*(ff 1*ff 2)+bb 0*(ff 1*ff 2)+bb 1*(ff 2*ff 0)+bb 1*(ff 2*ff 0)+bb 2*(ff 0*ff 1)+bb 2*(ff 0*ff 1)) (noZ 1)=_
  rw [bb0,bb1,bb2,ff0,ff1,ff2]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Fin.isValue,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,FC_noZ,BC_noZ,
    mul_one,map_sub,map_smul,map_add,←X_read,pow_two,Matrix.mul_apply]
  simp only [Fin.sum_univ_two,oneZ_sub,oneZ_smul,map_add,x_sq,
    X_anti 1 0 0 1,X_anti 1 1 0 1,X_anti 1 0 0 0,X_anti 1 0 1 1,X_anti 0 1 0 0,
    sub_mul,mul_sub,map_zero,map_neg]
  module

#print axioms actual_t_seed
#print axioms actual_v_seed
end AdS5CFT4.SUSY.CompactMixed
