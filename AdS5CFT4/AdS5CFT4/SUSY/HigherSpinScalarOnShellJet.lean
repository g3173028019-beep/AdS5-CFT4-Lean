import AdS5CFT4.SUSY.HigherSpinScalarJetData
/-! Full original scalar Euler identification for the selected
SU2 jet. The independent already checked JetData and explicit
finite-row potential avoid a large definitional unfolding. -/
noncomputable section
open Polynomial Matrix BigOperators
namespace AdS5CFT4.SUSY.HigherSpinScalar
open AdS5CFT4.Gauge
lemma test_euler_formula(i:ScalarLabel):
 euler testChart (weight euclidWeight) (pack zeroB testY) (.inr i)=
 D2 testChart zeroB (testY i)+scalarPotential testY (testY i):=by
 rw [euler_scalar]
 simp only [euclidWeight,one_smul,D2,scalarPotential]
lemma test_potential(U:M):
 scalarPotential testY U=
 bracket (aMat f) (bracket (aMat f) U)+bracket (bMat g) (bracket (bMat g) U):=by
 simp [scalarPotential,testY,Fin.sum_univ_succ]
theorem actual_test_euler(i:ScalarLabel):
 euler testChart (weight euclidWeight) (pack zeroB testY) (.inr i)=
 (![aMat fa,bMat gb,0,0,0,0]:ScalarLabel→M) i:=by
 rw [test_euler_formula,test_potential]
 fin_cases i
 · change D2 testChart zeroB (aMat f)+
    (bracket (aMat f) (bracket (aMat f) (aMat f))+
     bracket (bMat g) (bracket (bMat g) (aMat f)))=aMat fa
   rw [a_second,bracket_self,bracket_zero_right,zero_add,true_doubleA,a_add]
   simp [fa,sub_eq_add_neg]
 · change D2 testChart zeroB (bMat g)+
    (bracket (aMat f) (bracket (aMat f) (bMat g))+
     bracket (bMat g) (bracket (bMat g) (bMat g)))=bMat gb
   rw [b_second,bracket_self,bracket_zero_right,add_zero,true_doubleB,b_add]
   simp [gb,sub_eq_add_neg]
 all_goals change D2 testChart zeroB (0:M)+
   (bracket (aMat f) (bracket (aMat f) 0)+bracket (bMat g) (bracket (bMat g) 0))=0
 all_goals simp [zero_second]
theorem actual_on_shell_at_zero(i:ScalarLabel):
 (euler testChart (weight euclidWeight) (pack zeroB testY) (.inr i)).map (evalRingHom 0)=0 ∧
 (cov testChart zeroB 0 (euler testChart (weight euclidWeight) (pack zeroB testY) (.inr i))).map (evalRingHom 0)=0:=by
 rw [actual_test_euler]
 obtain ⟨A,B,D,E⟩:=actual_residual_values
 fin_cases i
 · change (aMat fa).map (evalRingHom 0)=0 ∧
    (cov testChart zeroB 0 (aMat fa)).map (evalRingHom 0)=0
   rw [a_derivative,if_pos rfl]
   exact ⟨evalA fa A,evalA _ D⟩
 · change (bMat gb).map (evalRingHom 0)=0 ∧
    (cov testChart zeroB 0 (bMat gb)).map (evalRingHom 0)=0
   rw [b_derivative,if_pos rfl]
   exact ⟨evalB gb B,evalB _ E⟩
 all_goals simp [zero_derivative]
#print axioms actual_test_euler
#print axioms actual_on_shell_at_zero
end AdS5CFT4.SUSY.HigherSpinScalar
