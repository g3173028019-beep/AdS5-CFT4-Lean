import AdS5CFT4.SUSY.StressMarginalLetters
/-! Four distinct actual chiral Poincare supercharges on the
same doubleton highest scalar. Their genuine graded signs produce
the Lorentz scalar contraction of two self-dual field strengths.
No P-translation can survive since the final occupations have no
right bosons. The nonlinear Lagrangian completion is not asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix
open scoped TensorProduct
def stepTwo:DoubleFock:=oddTwo (Q 1 0) (oddTwo (Q 0 0) primary)
def stepThree:DoubleFock:=oddTwo (Q 0 1) stepTwo
def marginal:DoubleFock:=oddTwo (Q 1 1) stepThree
theorem stepTwo_read:
 stepTwo=chiralA 1 ⊗ₜ[ℂ] chiralA 0-chiralA 0 ⊗ₜ[ℂ] chiralA 1:=by
 unfold stepTwo primary
 rw [oddTwo_read,Z_even,←chiralA,map_add,oddTwo_read,oddTwo_read,Z_even,A_odd,Q0_A,←chiralA]
 simp [TensorProduct.neg_tmul]
 abel
theorem stepThree_read:
 stepThree=(phase • field 0 1) ⊗ₜ[ℂ] chiralA 0+(-chiralA 1) ⊗ₜ[ℂ] (phase • field 0 0)-
    ((phase • field 0 0) ⊗ₜ[ℂ] chiralA 1+(-chiralA 0) ⊗ₜ[ℂ] (phase • field 0 1)):=by
 rw [stepThree,stepTwo_read]
 simp only [map_sub,oddTwo_read,Q1_A,A_odd]
lemma stepThree_factored:
 stepThree=phase • (field 0 1 ⊗ₜ[ℂ] chiralA 0-chiralA 1 ⊗ₜ[ℂ] field 0 0-
    field 0 0 ⊗ₜ[ℂ] chiralA 1+chiralA 0 ⊗ₜ[ℂ] field 0 1):=by
 rw [stepThree_read]
 simp only [TensorProduct.neg_tmul]
 simp only [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_add,smul_sub]
 abel
theorem four_Q_actual:
 marginal=(2:ℂ) • (field 0 1 ⊗ₜ[ℂ] field 0 1)-field 1 1 ⊗ₜ[ℂ] field 0 0-field 0 0 ⊗ₜ[ℂ] field 1 1:=by
 rw [marginal,stepThree_factored,map_smul]
 simp only [map_add,map_sub,oddTwo_read,Q_field,Q1_A,field_even,A_odd,
   TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,zero_add,
   TensorProduct.neg_tmul,←TensorProduct.smul_tmul',TensorProduct.tmul_smul]
 rw [field_sym 1 0]
 have H:phase • (field 0 1 ⊗ₜ[ℂ] field 0 1)-phase • (field 1 1 ⊗ₜ[ℂ] field 0 0)-
   phase • (field 0 0 ⊗ₜ[ℂ] field 1 1)+phase • (field 0 1 ⊗ₜ[ℂ] field 0 1)=
   phase • ((field 0 1 ⊗ₜ[ℂ] field 0 1)+(field 0 1 ⊗ₜ[ℂ] field 0 1)-
       (field 1 1 ⊗ₜ[ℂ] field 0 0)-(field 0 0 ⊗ₜ[ℂ] field 1 1)):=by
  simp only [smul_add,smul_sub];abel
 rw [H,smul_smul,phase_square,one_smul,←two_smul ℂ]
theorem marginal_K(a b:Fin 2):doubleOp (K a b) marginal=0:=by
 rw [four_Q_actual]
 simp [map_add,map_sub,map_smul,evenTwo_read,field_K]
theorem marginal_dimension:doubleOp energy marginal=(4:ℂ) • marginal:=by
 rw [four_Q_actual]
 have read(i j k l:Fin 2):doubleOp energy (field i j ⊗ₜ[ℂ] field k l)=
  (4:ℂ) • (field i j ⊗ₜ[ℂ] field k l):=by
   rw [evenTwo_read,field_dim,field_dim,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul]
   norm_num
 simp only [map_sub,map_smul,read,smul_sub,smul_smul]
 norm_num
#print axioms stepTwo_read
#print axioms stepThree_read
#print axioms four_Q_actual
#print axioms marginal_K
#print axioms marginal_dimension
end AdS5CFT4.SUSY.Singleton.Stress
