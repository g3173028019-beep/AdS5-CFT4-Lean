import AdS5CFT4.SUSY.StressDoubletonCurrentHighest
/-! Actual compact Lorentz and R Cartan reads of the six-state
current packet, all from the original oscillator bilinears.
This fixes the selected highest current at (Δ,jL,jR)=(3,1/2,1/2)
and Dynkin [1,0,1], rather than assigning a name from a character. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
def actualSlot:Fin 6→DoubleOcc:=
 ![(dyOcc,scalarOcc),(scalarOcc,dyOcc),(dzOcc,shiftedOcc),(shiftedOcc,dzOcc),
   (leftOcc,rightOcc),(rightOcc,leftOcc)]
theorem current_eigen(A:Module.End ℂ DoubleFock)(e:ℂ)
 (h:∀i,A (doubleBasis (actualSlot i))=e • doubleBasis (actualSlot i)):
 A currentPrimary=e • currentPrimary:=by
 have H0:=h 0;have H1:=h 1;have H2:=h 2;have H3:=h 3;have H4:=h 4;have H5:=h 5
 change A (doubleBasis (dyOcc,scalarOcc))=e • doubleBasis (dyOcc,scalarOcc) at H0
 change A (doubleBasis (scalarOcc,dyOcc))=e • doubleBasis (scalarOcc,dyOcc) at H1
 change A (doubleBasis (dzOcc,shiftedOcc))=e • doubleBasis (dzOcc,shiftedOcc) at H2
 change A (doubleBasis (shiftedOcc,dzOcc))=e • doubleBasis (shiftedOcc,dzOcc) at H3
 change A (doubleBasis (leftOcc,rightOcc))=e • doubleBasis (leftOcc,rightOcc) at H4
 change A (doubleBasis (rightOcc,leftOcc))=e • doubleBasis (rightOcc,leftOcc) at H5
 rw [actual_primary_combination,dy_occ,dz_occ,z_occ,y_occ,left_occ,right_occ]
 simp only [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,pair_basis,map_add,map_sub,map_smul,
   H0,H1,H2,H3,H4,H5,smul_add,smul_sub,mul_assoc,mul_left_comm e,mul_comm e]
lemma pair_eigen(A:Op)(u v:Occupation)(e f:ℂ)
 (hu:A (basis u)=e • basis u)(hv:A (basis v)=f • basis v):
 doubleOp A (doubleBasis (u,v))=(e+f) • doubleBasis (u,v):=by
 rw [←pair_basis,evenTwo_read,hu,hv,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul]
lemma double_diag(d:Diag)(p:DoubleOcc):
 doubleOp (diagOp d) (doubleBasis p)=(diagEig d p.1+diagEig d p.2) • doubleBasis p:=by
 rcases p with ⟨u,v⟩
 exact pair_eigen _ _ _ _ _ (diag_read d u) (diag_read d v)
lemma slot_dimension(i:Fin 6):dim (actualSlot i).1.1+dim (actualSlot i).2.1=3:=by
 fin_cases i <;>
  norm_num [actualSlot,leftOcc,rightOcc,dyOcc,dzOcc,scalarOcc,shiftedOcc,
   dim,na,nb,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply,Fin.sum_univ_two]
theorem current_energy:doubleOp energy currentPrimary=(3:ℂ) • currentPrimary:=by
 apply current_eigen
 intro i
 have H:=double_diag none (actualSlot i)
 change doubleOp energy (doubleBasis (actualSlot i))=(dim (actualSlot i).1.1+dim (actualSlot i).2.1) • doubleBasis (actualSlot i) at H
 rw [slot_dimension] at H
 exact H
def currentRWeight(a:Fin 4):ℂ:=if a=0 then 1 else if a=3 then -1 else 0
lemma slot_R(a:Fin 4)(i:Fin 6):rEig a (actualSlot i).1.2+rEig a (actualSlot i).2.2=currentRWeight a:=by
 have E0:labels.card=2:=by decide
 have E1:leftLabels.card=1:=by decide
 have E2:rightLabels.card=3:=by decide
 have E3:shiftedLabels.card=2:=by decide
 fin_cases i <;>fin_cases a <;>
  norm_num [currentRWeight,actualSlot,leftOcc,rightOcc,dyOcc,dzOcc,scalarOcc,shiftedOcc,rEig,E0,E1,E2,E3,
   labels,leftLabels,rightLabels,shiftedLabels]
theorem current_Rweight(a:Fin 4):
 doubleOp (R a a) currentPrimary=currentRWeight a • currentPrimary:=by
 apply current_eigen
 intro i
 have H:=double_diag (some a) (actualSlot i)
 change doubleOp (R a a) (doubleBasis (actualSlot i))=(rEig a (actualSlot i).1.2+rEig a (actualSlot i).2.2) • doubleBasis (actualSlot i) at H
 rw [slot_R] at H
 exact H
def spinEig(a:Bool)(p:Occupation):ℂ:=
 if a then ((p.1 (.inl 0):ℂ)-(p.1 (.inl 1):ℂ))/2
 else ((p.1 (.inr 0):ℂ)-(p.1 (.inr 1):ℂ))/2
lemma true_spin_basis(a:Bool)(p:Occupation):
 spinCartan a (basis p)=spinEig a p • basis p:=by
 rcases p with ⟨m,s⟩
 cases a <;>
  simp only [spinCartan,spinEig,Bool.false_eq_true,if_false,if_true,LinearMap.smul_apply,LinearMap.sub_apply,
    bosNum_read,smul_sub,smul_smul] <;> rw [←sub_smul] <;> congr 1 <;> ring
lemma slot_spin(a:Bool)(i:Fin 6):spinEig a (actualSlot i).1+spinEig a (actualSlot i).2=1/2:=by
 cases a <;>fin_cases i <;>
  norm_num [spinEig,actualSlot,leftOcc,rightOcc,dyOcc,dzOcc,scalarOcc,shiftedOcc,
   aStep,bStep,Finsupp.add_apply,Finsupp.single_apply]
theorem current_spin(a:Bool):
 doubleOp (spinCartan a) currentPrimary=(1/2:ℂ) • currentPrimary:=by
 apply current_eigen
 intro i
 have H:=pair_eigen (spinCartan a) _ _ _ _ (true_spin_basis a (actualSlot i).1) (true_spin_basis a (actualSlot i).2)
 change doubleOp (spinCartan a) (doubleBasis (actualSlot i))=(spinEig a (actualSlot i).1+spinEig a (actualSlot i).2) • doubleBasis (actualSlot i) at H
 rw [slot_spin] at H
 exact H
lemma slot_highest(a:Bool)(i:Fin 6):
 spinRaise a (basis (actualSlot i).1)=0 ∧ spinRaise a (basis (actualSlot i).2)=0:=by
 cases a <;>fin_cases i <;>
  simp [spinRaise,actualSlot,leftOcc,rightOcc,dyOcc,dzOcc,scalarOcc,shiftedOcc,
   annih_basis,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply]
theorem current_Lorentz_highest(a:Bool):doubleOp (spinRaise a) currentPrimary=0:=by
 suffices H:doubleOp (spinRaise a) currentPrimary=(0:ℂ) • currentPrimary from by simpa using H
 apply current_eigen
 intro i
 rw [←pair_basis,evenTwo_read,(slot_highest a i).1,(slot_highest a i).2]
 simp
#print axioms current_energy
#print axioms current_Rweight
#print axioms current_spin
#print axioms current_Lorentz_highest
end AdS5CFT4.SUSY.Singleton.Stress
