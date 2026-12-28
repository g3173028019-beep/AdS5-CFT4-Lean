import AdS5CFT4.SUSY.StressSpinMaskGram
import AdS5CFT4.SUSY.StressDoubletonCurrentWeights
/-! Actual compact quantum numbers of the mixed four-Q spin-two
singlet, built from the checked occupation packet. The numerical
conditions below involve only the computable colorless labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

def mTotals(t:MTerm):Bool:=decide
 (t.p.1.a+t.p.2.a=2 ∧ t.p.1.b+t.p.2.b=2 ∧ maskCount t.p.1.f+maskCount t.p.2.f=4)
def mRNeutral(t:MTerm)(i:Fin 4):Bool:=decide (maskBit t.p.1.f i≠maskBit t.p.2.f i)
set_option maxRecDepth 4096 in
lemma mTotals_cert:spinMaskClosed.all mTotals=true:=by decide +kernel
set_option maxRecDepth 4096 in
lemma mRNeutral_cert(i:Fin 4):spinMaskClosed.all (fun t=>mRNeutral t i)=true:=by
 fin_cases i <;>decide +kernel
lemma mTotal_mem(t:MTerm)(h:t∈spinMaskClosed):
 t.p.1.a+t.p.2.a=2 ∧ t.p.1.b+t.p.2.b=2 ∧ maskCount t.p.1.f+maskCount t.p.2.f=4:=by
 exact of_decide_eq_true (List.all_eq_true.mp mTotals_cert t h)
lemma mR_mem(t:MTerm)(h:t∈spinMaskClosed)(i:Fin 4):
 maskBit t.p.1.f i≠maskBit t.p.2.f i:=by
 exact of_decide_eq_true (List.all_eq_true.mp (mRNeutral_cert i) t h)
lemma mOcc_dim(c:MCol):dim (mOcc c).1=1+((c.a:ℂ)+c.b)/2:=by
 simp [mOcc,co,mColRead,bo,dim,na,nb,Fin.sum_univ_two,Finsupp.add_apply,Finsupp.single_apply]
lemma mOcc_spin(c:MCol)(a:Bool):spinEig a (mOcc c)=if a then (c.a:ℂ)/2 else (c.b:ℂ)/2:=by
 cases a <;>simp [spinEig,mOcc,co,mColRead,bo,Finsupp.add_apply,Finsupp.single_apply]
lemma mOcc_raise(c:MCol)(a:Bool):spinRaise a (basis (mOcc c))=0:=by
 cases a <;>simp [spinRaise,mOcc,co,mColRead,bo,annih_basis,aStep,bStep,Finsupp.single_apply,Finsupp.add_apply]
lemma mSlot_E(t:MTerm)(h:t∈spinMaskClosed):
 dim (mDoubleOcc t.p).1.1+dim (mDoubleOcc t.p).2.1=4:=by
 obtain ⟨A,B,_⟩:=mTotal_mem t h
 change dim (mOcc t.p.1).1+dim (mOcc t.p.2).1=4
 rw [mOcc_dim,mOcc_dim]
 have A':(t.p.1.a:ℂ)+t.p.2.a=2:=by exact_mod_cast A
 have B':(t.p.1.b:ℂ)+t.p.2.b=2:=by exact_mod_cast B
 linear_combination (A'+B')/2
lemma mSlot_spin(t:MTerm)(h:t∈spinMaskClosed)(a:Bool):
 spinEig a (mDoubleOcc t.p).1+spinEig a (mDoubleOcc t.p).2=1:=by
 obtain ⟨A,B,_⟩:=mTotal_mem t h
 change spinEig a (mOcc t.p.1)+spinEig a (mOcc t.p.2)=1
 rw [mOcc_spin,mOcc_spin]
 have A':(t.p.1.a:ℂ)+t.p.2.a=2:=by exact_mod_cast A
 have B':(t.p.1.b:ℂ)+t.p.2.b=2:=by exact_mod_cast B
 cases a <;>simp <;>first | linear_combination A'/2 | linear_combination B'/2
lemma mSlot_R(t:MTerm)(h:t∈spinMaskClosed)(i:Fin 4):
 rEig i (mDoubleOcc t.p).1.2+rEig i (mDoubleOcc t.p).2.2=0:=by
 have C:((maskCount t.p.1.f:ℂ)+maskCount t.p.2.f)=4:=by exact_mod_cast (mTotal_mem t h).2.2
 have B:=mR_mem t h i
 change rEig i (maskRead t.p.1.f)+rEig i (maskRead t.p.2.f)=0
 simp only [rEig,mask_count_actual,mask_mem]
 rcases E:maskBit t.p.1.f i <;>rcases F:maskBit t.p.2.f i <;>simp [E,F] at B ⊢ <;>
    linear_combination -C/4

theorem spin_mask_energy:doubleOp energy actualSpinTwo=(4:ℂ) • actualSpinTwo:=by
 rw [spin_closed_value,mEval_packet]
 apply packet_eigen
 intro i
 have H:=double_diag none (mSlots spinMaskClosed i)
 change doubleOp energy (doubleBasis (mSlots spinMaskClosed i))=
    (dim (mDoubleOcc (spinMaskClosed.get i).p).1.1+dim (mDoubleOcc (spinMaskClosed.get i).p).2.1) • doubleBasis (mSlots spinMaskClosed i) at H
 rwa [mSlot_E _ (List.get_mem _ _)] at H
theorem spin_mask_spin(a:Bool):doubleOp (spinCartan a) actualSpinTwo=(1:ℂ) • actualSpinTwo:=by
 rw [spin_closed_value,mEval_packet]
 apply packet_eigen
 intro i
 have H:=pair_eigen (spinCartan a) _ _ _ _ (true_spin_basis a (mSlots spinMaskClosed i).1) (true_spin_basis a (mSlots spinMaskClosed i).2)
 change doubleOp (spinCartan a) (doubleBasis (mSlots spinMaskClosed i))=
    (spinEig a (mDoubleOcc (spinMaskClosed.get i).p).1+spinEig a (mDoubleOcc (spinMaskClosed.get i).p).2) • doubleBasis (mSlots spinMaskClosed i) at H
 rwa [mSlot_spin _ (List.get_mem _ _) a] at H
theorem spin_mask_Rdiag(i:Fin 4):doubleOp (R i i) actualSpinTwo=0:=by
 suffices E:doubleOp (R i i) actualSpinTwo=(0:ℂ) • actualSpinTwo by simpa using E
 rw [spin_closed_value,mEval_packet]
 apply packet_eigen
 intro j
 have H:=double_diag (some i) (mSlots spinMaskClosed j)
 change doubleOp (R i i) (doubleBasis (mSlots spinMaskClosed j))=
    (rEig i (mDoubleOcc (spinMaskClosed.get j).p).1.2+rEig i (mDoubleOcc (spinMaskClosed.get j).p).2.2) • doubleBasis (mSlots spinMaskClosed j) at H
 rwa [mSlot_R _ (List.get_mem _ _) i] at H
theorem spin_mask_highest(a:Bool):doubleOp (spinRaise a) actualSpinTwo=0:=by
 suffices E:doubleOp (spinRaise a) actualSpinTwo=(0:ℂ) • actualSpinTwo by simpa using E
 rw [spin_closed_value,mEval_packet]
 apply packet_eigen
 intro i
 change doubleOp (spinRaise a) (doubleBasis (mDoubleOcc (spinMaskClosed.get i).p))=_
 rw [←pair_basis,evenTwo_read]
 simp [mDoubleOcc,mOcc_raise]
theorem spin_mask_Rsinglet(a b:Fin 4):doubleOp (R a b) actualSpinTwo=0:=by
 by_cases h:a=b
 · subst b;exact spin_mask_Rdiag a
 · exact spin_mask_Roff a b h

#print axioms spin_mask_energy
#print axioms spin_mask_spin
#print axioms spin_mask_highest
#print axioms spin_mask_Rsinglet
end AdS5CFT4.SUSY.Singleton.Stress
