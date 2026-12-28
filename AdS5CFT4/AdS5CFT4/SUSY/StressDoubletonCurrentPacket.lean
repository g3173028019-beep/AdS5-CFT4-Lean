import AdS5CFT4.SUSY.StressDoubletonCurrentHighest
import AdS5CFT4.SUSY.DoubleFockFinitePacket
/-! Six actual orthogonal oscillator occupations for the selected
mixed R-current primary. The four derivative components and two
fermion components arise from the checked Q/P calculation. Their
weights and norm are measured in the existing positive Fock form. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix
open scoped TensorProduct
def currentSlot:Fin 6→DoubleOcc:=
 ![(dyOcc,scalarOcc),(scalarOcc,dyOcc),(dzOcc,shiftedOcc),(shiftedOcc,dzOcc),
   (leftOcc,rightOcc),(rightOcc,leftOcc)]
def currentCoeff:Fin 6→ℂ:=
 ![(1/2)*(ε1*ε3),(1/2)*(ε1*ε3),-((1/2)*(ε1*ε3)),-((1/2)*(ε1*ε3)),
 -(ε1*ε2),ε1*ε2]
def slotTag(u:DoubleOcc):Finset (Fin 4)×Finset (Fin 4)×ℕ:=
 (u.1.2,u.2.2,u.1.1 (.inl 0))
lemma slot_inj:Function.Injective currentSlot:=by
 intro i j h
 have E:=congrArg slotTag h
 fin_cases i <;>fin_cases j <;>
  simp [slotTag,currentSlot,leftOcc,rightOcc,dyOcc,dzOcc,scalarOcc,shiftedOcc,
   leftLabels,rightLabels,labels,shiftedLabels,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply] at E ⊢
 all_goals exact (by decide : ¬ _) E
lemma route(p:Prop) [Decidable p] (x y:ℂ):
 (if p then x else 0)*y=if p then x*y else 0:=by split <;>simp
lemma actual_packet:currentPrimary=packet currentSlot currentCoeff:=by
 apply doubleBasis.repr.injective
 ext t
 change doubleCoord t currentPrimary=doubleCoord t (packet currentSlot currentCoeff)
 rw [actual_primary_combination,dy_occ,dz_occ,z_occ,y_occ,left_occ,right_occ]
 simp only [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,pair_basis,map_add,map_sub,map_smul,doubleCoord_basis,smul_eq_mul]
 unfold packet currentSlot currentCoeff
 simp [map_sum,map_smul,doubleCoord_basis,smul_eq_mul,Fin.sum_univ_succ]
 ring_nf
 simp only [route,neg_mul]
 ring
lemma actual_slot_weight(i:Fin 6):doubleWeight (currentSlot i)=1:=by
 fin_cases i <;>
  simp [currentSlot,doubleWeight,gramWeight,leftOcc,rightOcc,dyOcc,dzOcc,scalarOcc,shiftedOcc,
   aStep,bStep,Finsupp.add_apply,Finsupp.single_apply,Fintype.prod_sum_type,Fin.prod_univ_two]
theorem measured_current_norm:(doubleGram currentPrimary currentPrimary).re=3:=by
 rw [actual_packet,packet_norm currentSlot slot_inj]
 simp only [actual_slot_weight,one_mul]
 rcases eps1_sign with h1|h1 <;>rcases eps2_sign with h2|h2 <;>rcases eps3_sign with h3|h3 <;>
  norm_num [currentCoeff,h1,h2,h3,Fin.sum_univ_succ,Complex.normSq_apply,Complex.div_re,Complex.div_im]
#print axioms actual_packet
#print axioms measured_current_norm
end AdS5CFT4.SUSY.Singleton.Stress
