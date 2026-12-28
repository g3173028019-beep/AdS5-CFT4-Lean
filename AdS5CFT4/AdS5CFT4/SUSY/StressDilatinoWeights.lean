import AdS5CFT4.SUSY.StressDilatinoThreeQ
import AdS5CFT4.SUSY.StressDoubletonCurrentWeights
/-! The selected normalized chiral spinor is not a translated
scalar. Actual K and compact raising operators annihilate it; the
oscillator Cartans give Δ=7/2, (jL,jR)=(1/2,0), and fundamental
SU(4) in this chirality convention. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

lemma dil_eigen(A:Module.End ℂ DoubleFock)(e:ℂ)
    (h:∀i,A (doubleBasis (dilSlot i))=e • doubleBasis (dilSlot i)):
    A dilatinoQ3=e • dilatinoQ3:=by
  rw [actual_dilatino_packet,map_smul,packet_eigen _ _ _ _ h,smul_comm]
lemma dil_energy_slot(i:Fin 4):dim (dilSlot i).1.1+dim (dilSlot i).2.1=7/2:=by
  fin_cases i <;>norm_num [dilSlot,dilFOcc,tenOcc,dim,na,nb,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply,Fin.sum_univ_two]
theorem actual_dilatino_energy:doubleOp energy dilatinoQ3=(7/2:ℂ) • dilatinoQ3:=by
  apply dil_eigen
  intro i
  have H:=double_diag none (dilSlot i)
  change doubleOp energy (doubleBasis (dilSlot i))=(dim (dilSlot i).1.1+dim (dilSlot i).2.1) • doubleBasis (dilSlot i) at H
  rw [dil_energy_slot] at H
  exact H

def dilRweight(a:Fin 4):ℂ:=if a=0 then 3/4 else -1/4
theorem dil_R_slot(a:Fin 4)(i:Fin 4):
    rEig a (dilSlot i).1.2+rEig a (dilSlot i).2.2=dilRweight a:=by
  fin_cases i <;>fin_cases a <;>norm_num [dilSlot,dilFOcc,tenOcc,leftLabels,rEig,dilRweight]
theorem actual_dilatino_Rweight(a:Fin 4):doubleOp (R a a) dilatinoQ3=dilRweight a • dilatinoQ3:=by
  apply dil_eigen
  intro i
  have H:=double_diag (some a) (dilSlot i)
  change doubleOp (R a a) (doubleBasis (dilSlot i))=(rEig a (dilSlot i).1.2+rEig a (dilSlot i).2.2) • doubleBasis (dilSlot i) at H
  rw [dil_R_slot] at H
  exact H
theorem actual_dilatino_spin(a:Bool):doubleOp (spinCartan a) dilatinoQ3=(if a then (1/2:ℂ) else 0) • dilatinoQ3:=by
  apply dil_eigen
  intro i
  have H:=pair_eigen (spinCartan a) _ _ _ _ (true_spin_basis a (dilSlot i).1) (true_spin_basis a (dilSlot i).2)
  have E:spinEig a (dilSlot i).1+spinEig a (dilSlot i).2=if a then (1/2:ℂ) else 0:=by
    cases a <;>fin_cases i <;>norm_num [dilSlot,dilFOcc,tenOcc,spinEig,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply]
  rwa [E] at H

lemma dil_Rraise(a b:Fin 4)(h:a<b)(i:Fin 2):R a b (dilLetter i)=0:=by
  exact Rneutral _ _ _ _ h (neutral_left a b h)
lemma field_Rraise(a b:Fin 4)(h:a<b)(i j:Fin 2):R a b (field i j)=0:=by
  exact Rneutral _ _ _ _ h (Or.inl (by simp))
theorem actual_dilatino_Rhighest(a b:Fin 4)(h:a<b):doubleOp (R a b) dilatinoQ3=0:=by
  rw [actual_dilatino_Q3]
  simp [map_sub,map_add,map_smul,evenTwo_read,dil_Rraise a b h,field_Rraise a b h]
lemma dilLetter_K(a b:Fin 2)(i:Fin 2):K a b (dilLetter i)=0:=by
  unfold dilLetter
  fin_cases a <;>fin_cases i <;>simp [tenOcc,K,Module.End.mul_apply,annih_basis,aStep,Finsupp.single_apply,Finsupp.tsub_apply]
theorem actual_dilatino_K(a b:Fin 2):doubleOp (K a b) dilatinoQ3=0:=by
  rw [actual_dilatino_Q3]
  simp [map_sub,map_add,map_smul,evenTwo_read,dilLetter_K,field_K]

lemma dil_raise0(a:Bool):spinRaise a (dilLetter 0)=0:=by
  cases a <;>simp [dilLetter,tenOcc,spinRaise,Module.End.mul_apply,annih_basis,aStep,Finsupp.single_apply]
lemma dil_raise1(a:Bool):spinRaise a (dilLetter 1)=if a then dilLetter 0 else 0:=by
  cases a <;>simp [dilLetter,tenOcc,spinRaise,Module.End.mul_apply,annih_basis,aStep,Finsupp.single_apply,create_basis]
lemma field_raise00(a:Bool):spinRaise a (field 0 0)=0:=by
  cases a <;>simp [field,spinRaise,Module.End.mul_apply,annih_basis,aStep,Finsupp.single_apply,Finsupp.add_apply]
lemma field_raise01(a:Bool):spinRaise a (field 0 1)=if a then field 0 0 else 0:=by
  cases a <;>simp [field,spinRaise,Module.End.mul_apply,annih_basis,aStep,Finsupp.single_apply,Finsupp.add_apply,create_basis]
theorem actual_dilatino_Lorentz_highest(a:Bool):doubleOp (spinRaise a) dilatinoQ3=0:=by
  rw [actual_dilatino_Q3]
  simp only [map_smul,map_sub,map_add,evenTwo_read,dil_raise0,dil_raise1,field_raise00,field_raise01]
  cases a <;>simp

#print axioms actual_dilatino_energy
#print axioms actual_dilatino_Rhighest
#print axioms actual_dilatino_Lorentz_highest
#print axioms actual_dilatino_K
end AdS5CFT4.SUSY.Singleton.Stress
