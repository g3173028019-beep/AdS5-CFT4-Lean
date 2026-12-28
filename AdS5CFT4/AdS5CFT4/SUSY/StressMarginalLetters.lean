import AdS5CFT4.SUSY.StressDoubletonSeed
/-! Actual one-site chiral descendants of the selected scalar.
Removing label 0 then 1 produces the genuine Fock self-dual
field-strength polarization a_i† a_j† |0>. The shared measured
exterior phase is not set by an arbitrary convention. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open IndexDifferential (parityOp parity_read)
def lastLabel:Finset (Fin 4):={1}
def eta0:ℂ:=fermSign 0 lastLabel
def eta1:ℂ:=fermSign 1 ∅
def phase:ℂ:=eta0*eta1
lemma eta0_sign:eta0=1∨eta0= -1:=(fermSign_absent _ _ (by decide)).1
lemma eta1_sign:eta1=1∨eta1= -1:=(fermSign_absent _ _ (by decide)).1
lemma phase_sign:phase=1∨phase= -1:=by
 rcases eta0_sign with e|e <;>rcases eta1_sign with f|f <;>simp [phase,e,f]
lemma phase_square:phase*phase=1:=by rcases phase_sign with e|e <;>norm_num [e]
def chiralA(i:Fin 2):Fock:=Q i 0 Z
def field(i j:Fin 2):Fock:=basis (aStep i+aStep j,∅)
lemma A_read(i:Fin 2):chiralA i=eta0 • basis (aStep i,lastLabel):=by
 unfold chiralA Q Z
 rw [Module.End.mul_apply,fAnnih_basis_present _ _ _ (by decide),show labels.erase 0=lastLabel by decide,
     map_smul,create_basis,zero_add]
 rfl
theorem field_sym(i j:Fin 2):field i j=field j i:=by simp [field,add_comm]
lemma A_odd(i:Fin 2):parityOp (chiralA i)= -(chiralA i):=by
 rw [A_read,map_smul,parity_read,show lastLabel.card=1 by decide,pow_one,smul_smul,mul_neg_one,neg_smul]
lemma field_even(i j:Fin 2):parityOp (field i j)=field i j:=by
 unfold field;rw [parity_read];simp
lemma Q0_A(i j:Fin 2):Q i 0 (chiralA j)=0:=by
 rw [A_read,map_smul]
 unfold Q
 rw [Module.End.mul_apply,fAnnih_basis_absent _ _ _ (by decide),map_zero,smul_zero]
theorem Q1_A(i j:Fin 2):Q i 1 (chiralA j)=phase • field i j:=by
 rw [A_read,map_smul]
 unfold Q
 rw [Module.End.mul_apply,fAnnih_basis_present _ _ _ (by decide),show lastLabel.erase 1=∅ by decide,
   map_smul,create_basis,smul_smul]
 unfold phase eta1 field
 simp [aStep,add_comm]
lemma Q_field(i j k:Fin 2)(a:Fin 4):Q i a (field j k)=0:=by
 unfold Q field
 rw [Module.End.mul_apply,fAnnih_basis_absent _ _ _ (by simp),map_zero]
lemma field_legal(i j:Fin 2):central (field i j)=0:=by
 unfold field
 rw [central_read]
 have A:na (aStep i+aStep j)=2:=by
  fin_cases i <;>fin_cases j <;>simp [na,aStep,Fin.sum_univ_two,Finsupp.add_apply,Finsupp.single_apply]
 have B:nb (aStep i+aStep j)=0:=by simp [nb,aStep,Finsupp.add_apply,Finsupp.single_apply]
 rw [(charge_zero_iff _ _).mpr (by simp [legal,A,B]),zero_smul]
lemma field_dim(i j:Fin 2):energy (field i j)=(2:ℂ) • field i j:=by
 unfold field
 rw [energy_read]
 congr 1
 fin_cases i <;>fin_cases j <;>norm_num [dim,na,nb,aStep,Fin.sum_univ_two,Finsupp.add_apply,Finsupp.single_apply]
lemma field_K(i j a b:Fin 2):K a b (field i j)=0:=by
 unfold K field
 simp [Module.End.mul_apply,annih_basis,aStep,Finsupp.add_apply,Finsupp.single_apply]
#print axioms Q1_A
#print axioms field_legal
#print axioms field_dim
#print axioms field_K
end AdS5CFT4.SUSY.Singleton.Stress
