import AdS5CFT4.SUSY.StressDoubletonSeed
/-! Literal one-site letters reached by Q_{0,1}, barQ_{0,2}
from the scalar highest vector. All signs remain the actually
measured exterior insertion signs, so the mixed descendant and
pre-existing R rotation use the very same phases. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open IndexDifferential (parityOp parity_read)
def leftLabels:Finset (Fin 4):={0}
def rightLabels:Finset (Fin 4):={0,1,2}
def shiftedLabels:Finset (Fin 4):={0,2}
def ε1:ℂ:=fermSign 1 leftLabels
def ε2:ℂ:=fermSign 2 labels
def ε3:ℂ:=fermSign 2 leftLabels
lemma eps1_sign:ε1=1∨ε1= -1:=(fermSign_absent _ _ (by decide)).1
lemma eps2_sign:ε2=1∨ε2= -1:=(fermSign_absent _ _ (by decide)).1
lemma eps3_sign:ε3=1∨ε3= -1:=(fermSign_absent _ _ (by decide)).1
lemma eps_ne:ε1≠0∧ε2≠0∧ε3≠0:=by
 rcases eps1_sign with h1|h1 <;>rcases eps2_sign with h2|h2 <;>rcases eps3_sign with h3|h3 <;>simp [h1,h2,h3]
def leftF:Fock:=Q 0 1 Z
def rightF:Fock:=Qbar 0 2 Z
def Y:Fock:=R 2 1 Z
def DY:Fock:=P 0 0 Y
def DZ:Fock:=P 0 0 Z
lemma left_read:leftF=ε1 • basis (aStep 0,leftLabels):=by
 unfold leftF Z ε1 Q
 rw [Module.End.mul_apply,fAnnih_basis_present 1 _ _ (by decide)]
 rw [show labels.erase 1=leftLabels by decide,map_smul,create_basis,zero_add]
 rfl
lemma right_read:rightF=ε2 • basis (bStep 0,rightLabels):=by
 unfold rightF Z ε2
 rw [Qbar_basis _ _ _ _ (by decide),zero_add,show Insert.insert (2:Fin 4) labels=rightLabels by decide]
lemma shifted_read:Y=(ε1*ε3) • basis (0,shiftedLabels):=by
 unfold Y Z
 rw [R_swap _ _ _ _ (by decide) (by decide)]
 rw [show labels.erase 1=leftLabels by decide,show Insert.insert (2:Fin 4) leftLabels=shiftedLabels by decide]
 rfl
lemma dy_read:DY=(ε1*ε3) • basis (bStep 0+aStep 0,shiftedLabels):=by
 rw [DY,shifted_read,map_smul,P_basis,zero_add]
lemma dz_read:DZ=basis (bStep 0+aStep 0,labels):=by
 rw [DZ,Z,P_basis,zero_add]
theorem actual_same_site:Qbar 0 2 leftF=DY:=by
 rw [left_read,map_smul,Qbar_basis _ _ _ _ (by decide),show Insert.insert (2:Fin 4) leftLabels=shiftedLabels by decide,dy_read]
 change ε1 • (ε3 • basis (aStep 0+bStep 0,shiftedLabels))=_
 rw [smul_smul,add_comm (aStep 0) (bStep 0)]
lemma left_odd:parityOp leftF= -leftF:=by
 rw [left_read,map_smul,parity_read]
 have H:leftLabels.card=1:=by decide
 rw [H,pow_one,smul_smul,mul_neg_one,neg_smul]
lemma right_odd:parityOp rightF= -rightF:=by
 rw [right_read,map_smul,parity_read]
 have H:rightLabels.card=3:=by decide
 rw [H]
 norm_num
 module
lemma unit_boson_K(s:Finset (Fin 4))(i j:Fin 2):
 K i j (basis (bStep 0+aStep 0,s))=if i=0∧j=0 then basis (0,s) else 0:=by
 fin_cases i <;>fin_cases j <;>
 simp [K,Module.End.mul_apply,annih_basis,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]
lemma zero_boson_K(s:Finset (Fin 4))(i j:Fin 2):K i j (basis (0,s))=0:=by
 simp [K,Module.End.mul_apply,annih_basis]
theorem KK_DY(i j:Fin 2):K i j DY=if i=0∧j=0 then Y else 0:=by
 rw [dy_read,map_smul,unit_boson_K,shifted_read]
 split <;>simp
theorem KK_DZ(i j:Fin 2):K i j DZ=if i=0∧j=0 then Z else 0:=by
 rw [dz_read,unit_boson_K,Z]
lemma KK_Y(i j:Fin 2):K i j Y=0:=by rw [shifted_read,map_smul,zero_boson_K,smul_zero]
lemma KK_left(i j:Fin 2):K i j leftF=0:=by
 rw [left_read,map_smul]
 fin_cases i <;>fin_cases j <;>
 simp [K,Module.End.mul_apply,annih_basis,aStep,Finsupp.single_apply,Finsupp.tsub_apply]
lemma KK_right(i j:Fin 2):K i j rightF=0:=by
 rw [right_read,map_smul]
 simp [K,Module.End.mul_apply,annih_basis,bStep,Finsupp.single_apply]
#print axioms actual_same_site
#print axioms left_odd
#print axioms KK_DY
#print axioms KK_left
#print axioms KK_right
end AdS5CFT4.SUSY.Singleton.Stress
