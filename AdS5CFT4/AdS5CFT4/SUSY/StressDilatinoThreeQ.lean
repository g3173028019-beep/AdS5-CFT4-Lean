import AdS5CFT4.SUSY.StressChiralTen
import AdS5CFT4.SUSY.StressMarginalLetters
import AdS5CFT4.SUSY.DoubleFockFinitePacket
/-! Selected highest chiral spin-1/2 dilatino descendant of the
stress multiplet. Apply the genuine third Q to the already checked
10 highest state, preserving measured exterior phases. The four
distinct actual tensor occupations give squared norm 6. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential (parityOp parity_read)

def dilLetter(i:Fin 2):Fock:=basis (tenOcc true i)
def dilPhase:ℂ:=fermSign 0 ∅
lemma dil_phase_sign:dilPhase=1∨dilPhase= -1:=(fermSign_absent _ _ (by decide)).1
lemma dil_phase_norm:Complex.normSq dilPhase=1:=by
  rcases dil_phase_sign with h|h <;>norm_num [h,Complex.normSq_apply]
lemma dilLetter_odd(i:Fin 2):parityOp (dilLetter i)= -(dilLetter i):=by
  unfold dilLetter
  rw [parity_read]
  simp only [tenOcc,if_true,leftLabels,Finset.card_singleton,pow_one]
  exact neg_one_smul ℂ (basis (aStep i,{0}):Fock)
lemma Q_dilLetter(i:Fin 2):Q 0 0 (dilLetter i)=dilPhase • field 0 i:=by
  unfold dilLetter tenOcc
  simp only [if_true]
  unfold Q
  rw [Module.End.mul_apply,fAnnih_basis_present _ _ _ (by decide),
    show leftLabels.erase 0=∅ by decide,map_smul,create_basis]
  simp [dilPhase,field,aStep,add_comm]
def dilatinoQ3:DoubleFock:=oddTwo (Q 0 0) (tenChild true)

theorem actual_dilatino_Q3:
    dilatinoQ3=dilPhase • (field 0 1 ⊗ₜ[ℂ] dilLetter 0-dilLetter 1 ⊗ₜ[ℂ] field 0 0-
      field 0 0 ⊗ₜ[ℂ] dilLetter 1+dilLetter 0 ⊗ₜ[ℂ] field 0 1):=by
  rw [dilatinoQ3,ten_actual,map_sub]
  simp only [doubleBasis,Module.Basis.tensorProduct_apply']
  change oddTwo (Q 0 0) (dilLetter 1 ⊗ₜ[ℂ] dilLetter 0)-
    oddTwo (Q 0 0) (dilLetter 0 ⊗ₜ[ℂ] dilLetter 1)=_
  rw [oddTwo_read,oddTwo_read,Q_dilLetter,Q_dilLetter,dilLetter_odd,dilLetter_odd]
  have L (u v:Fock): (dilPhase • u) ⊗ₜ[ℂ] v=dilPhase • (u ⊗ₜ[ℂ] v):=by
    rw [←TensorProduct.smul_tmul']
  have R (u v:Fock):u ⊗ₜ[ℂ] (dilPhase • v)=dilPhase • (u ⊗ₜ[ℂ] v):=TensorProduct.tmul_smul _ _ _
  have N(u v:Fock):(-u) ⊗ₜ[ℂ] (dilPhase • v)= -(dilPhase • (u ⊗ₜ[ℂ] v)):=by
    rw [TensorProduct.neg_tmul,R]
  rw [N,N,L,L]
  simp only [smul_sub,smul_add]
  abel

def dilFOcc(i j:Fin 2):Occupation:=(aStep i+aStep j,∅)
def dilSlot:Fin 4→DoubleOcc:=![(dilFOcc 0 1,tenOcc true 0),(tenOcc true 1,dilFOcc 0 0),
  (dilFOcc 0 0,tenOcc true 1),(tenOcc true 0,dilFOcc 0 1)]
def dilCoeff:Fin 4→ℂ:=![1,-1,-1,1]
lemma dil_slot_inj:Function.Injective dilSlot:=by
  intro i j E
  have H:=congrArg (fun p:DoubleOcc=>p.1.2.card) E
  have J:=congrArg (fun p:DoubleOcc=>p.1.1 (.inl 1)) E
  fin_cases i <;>fin_cases j <;>simp [dilSlot,dilFOcc,tenOcc,leftLabels,aStep,Finsupp.add_apply,Finsupp.single_apply] at H J ⊢

theorem actual_dilatino_packet:dilatinoQ3=dilPhase • packet dilSlot dilCoeff:=by
  rw [actual_dilatino_Q3]
  congr 1
  have E0:field 0 1 ⊗ₜ[ℂ] dilLetter 0=doubleBasis (dilSlot 0):=by simp [dilSlot,dilFOcc,field,dilLetter,doubleBasis]
  have E1:dilLetter 1 ⊗ₜ[ℂ] field 0 0=doubleBasis (dilSlot 1):=by simp [dilSlot,dilFOcc,field,dilLetter,doubleBasis]
  have E2:field 0 0 ⊗ₜ[ℂ] dilLetter 1=doubleBasis (dilSlot 2):=by simp [dilSlot,dilFOcc,field,dilLetter,doubleBasis]
  have E3:dilLetter 0 ⊗ₜ[ℂ] field 0 1=doubleBasis (dilSlot 3):=by simp [dilSlot,dilFOcc,field,dilLetter,doubleBasis]
  rw [E0,E1,E2,E3]
  unfold packet
  rw [Fin.sum_univ_four]
  have C0:dilCoeff 0=1:=rfl
  have C1:dilCoeff 1= -1:=rfl
  have C2:dilCoeff 2= -1:=rfl
  have C3:dilCoeff 3=1:=rfl
  rw [C0,C1,C2,C3,one_smul,one_smul]
  have M(v:DoubleFock):(-1:ℂ) • v= -v:=neg_one_smul ℂ v
  rw [M,M]
  abel

lemma dil_weight(i:Fin 4):doubleWeight (dilSlot i)=if i=0∨i=3 then 1 else 2:=by
  fin_cases i <;>norm_num [dilSlot,dilFOcc,tenOcc,doubleWeight,gramWeight,aStep,bStep,
   Finsupp.single_apply,Finsupp.add_apply,Fintype.prod_sum_type,Fin.prod_univ_two]
theorem actual_dilatino_norm:(doubleGram dilatinoQ3 dilatinoQ3).re=6:=by
  rw [actual_dilatino_packet]
  have H:dilPhase • packet dilSlot dilCoeff=packet dilSlot (fun i=>dilPhase*dilCoeff i):=by
    unfold packet
    simp only [smul_sum,smul_smul]
  rw [H,packet_norm _ dil_slot_inj]
  simp only [dil_weight,Complex.normSq_mul,dil_phase_norm,one_mul]
  norm_num [Fin.sum_univ_four,dilCoeff,Complex.normSq_apply]

#print axioms actual_dilatino_Q3
#print axioms actual_dilatino_packet
#print axioms actual_dilatino_norm
end AdS5CFT4.SUSY.Singleton.Stress
