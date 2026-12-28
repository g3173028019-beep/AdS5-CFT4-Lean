import AdS5CFT4.SUSY.CylinderSpinRotor
import AdS5CFT4.SUSY.CylinderRadiusFrame
/-! Actual even spin representation of unit quaternions, in
the original Lorentzian Clifford algebra. This is the common
left-frame lift for the right-invariant sphere seed and
prevents counting two arbitrary frame notations as separate Q. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
def J(i:Fin 3):M32:= -(sp i*vol)
lemma vol_sp0:vol*sp 0=sp 0*sp 1*sp 2*sp 0:=rfl
lemma vol_comm(i:Fin 3):vol*sp i=sp i*vol:=by
 fin_cases i
 · change vol*sp 0=sp 0*vol
   rw [spv0]
   unfold vol
   rw [mul_assoc (sp 0*sp 1),sp_anti 2 0 (by decide)]
   calc
    _= -(sp 0*(sp 1*sp 0)*sp 2):=by noncomm_ring
    _= (sp 0*sp 0)*sp 1*sp 2:=by rw [sp_anti 1 0 (by decide)];noncomm_ring
    _=_:=by rw [sp_sq,one_mul]
 · change vol*sp 1=sp 1*vol
   rw [spv1]
   unfold vol
   rw [mul_assoc (sp 0*sp 1),sp_anti 2 1 (by decide)]
   calc
    _= -(sp 0*(sp 1*sp 1)*sp 2):=by noncomm_ring
    _=_:=by rw [sp_sq,mul_one]
 · change vol*sp 2=sp 2*vol
   rw [spv2]
   unfold vol
   rw [mul_assoc,sp_sq,mul_one]
lemma J0:J 0= -(sp 1*sp 2):=by rw [J,spv0]
lemma J1:J 1=sp 0*sp 2:=by rw [J,spv1,neg_neg]
lemma J2:J 2= -(sp 0*sp 1):=by rw [J,spv2]
lemma Jmul(i j:Fin 3):J i*J j= -(sp i*sp j):=by
 unfold J
 rw [neg_mul,mul_neg,neg_neg]
 calc
  _=sp i*(vol*sp j)*vol:=by noncomm_ring
  _=(sp i*sp j)*(vol*vol):=by rw [vol_comm j];noncomm_ring
  _=_:=by rw [vol_sq,mul_neg,mul_one]
lemma Jsq(i:Fin 3):J i*J i= -(1:M32):=by rw [Jmul,sp_sq]
lemma J01:J 0*J 1=J 2:=by rw [Jmul,J2]
lemma J12:J 1*J 2=J 0:=by rw [Jmul,J0]
lemma J20:J 2*J 0=J 1:=by rw [Jmul,J1,sp_anti 2 0 (by decide),neg_neg]
lemma J10:J 1*J 0= -J 2:=by rw [Jmul,J2,sp_anti 1 0 (by decide)]
lemma J21:J 2*J 1= -J 0:=by rw [Jmul,J0,sp_anti 2 1 (by decide)]
lemma J02:J 0*J 2= -J 1:=by rw [Jmul,J1]
lemma J_even(i:Fin 3):evenOp (J i):=by
 fin_cases i
 · change evenOp (J 0);rw [J0,←neg_one_smul ℂ];exact evenSmul _ (pair_even _ _)
 · change evenOp (J 1);rw [J1];exact pair_even _ _
 · change evenOp (J 2);rw [J2,←neg_one_smul ℂ];exact evenSmul _ (pair_even _ _)
lemma J_real(i:Fin 3):realOperator (J i):=by
 unfold J vol sp
 have hp:realOperator (g10 (idx i)*(g10 (idx 0)*g10 (idx 1)*g10 (idx 2))):=
  realOp_mul (Majorana_Clifford _) (realOp_mul (realOp_mul (Majorana_Clifford _) (Majorana_Clifford _)) (Majorana_Clifford _))
 have E:-(g10 (idx i)*(g10 (idx 0)*g10 (idx 1)*g10 (idx 2)))=(((-1:ℝ):ℂ)) • (g10 (idx i)*(g10 (idx 0)*g10 (idx 1)*g10 (idx 2))):=by simp
 rw [E];exact realOp_real_smul _ _ hp
lemma J_T(i:Fin 3):J i*T=T*J i:=by
 unfold J
 rw [neg_mul,mul_neg,mul_assoc,show vol*T= -(T*vol) by rw [T_vol,neg_neg],
 mul_neg,←mul_assoc (sp i),show sp i*T= -(T*sp i) by rw [T_anti i,neg_neg],neg_mul,neg_neg,mul_assoc]
lemma J_vol(i:Fin 3):J i*vol=vol*J i:=by
 unfold J
 rw [neg_mul,mul_neg,mul_assoc,←mul_assoc vol,vol_comm i,mul_assoc]
lemma J_rotor(i:Fin 3):J i*rotorGen=rotorGen*J i:=by
 unfold rotorGen
 rw [←mul_assoc,J_T,mul_assoc,J_vol,←mul_assoc]
def qLift(q:H):M32:=(q.re:ℂ) • (1:M32)+(q.imI:ℂ) • J 0+
 (q.imJ:ℂ) • J 1+(q.imK:ℂ) • J 2
lemma qLift_one:qLift (1:H)=1:=by simp [qLift]
lemma qLift_even(q:H):evenOp (qLift q):=
 evenAdd (evenAdd (evenAdd (evenSmul _ (by unfold evenOp;rw [mul_one,one_mul])) (evenSmul _ (J_even _))) (evenSmul _ (J_even _))) (evenSmul _ (J_even _))
lemma qLift_real(q:H):realOperator (qLift q):=
 realOp_add (realOp_add (realOp_add (realOp_real_smul _ _ (by intro v;simp)) (realOp_real_smul _ _ (J_real _))) (realOp_real_smul _ _ (J_real _))) (realOp_real_smul _ _ (J_real _))
lemma qLift_rotor(q:H):qLift q*rotorGen=rotorGen*qLift q:=by
 unfold qLift
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,J_rotor]
lemma qLift_vol(q:H):qLift q*vol=vol*qLift q:=by
 unfold qLift
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,J_vol]
theorem actual_spin_quaternion(q p:H):qLift (q*p)=qLift q*qLift p:=by
 unfold qLift
 simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
 push_cast
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_smul,Jsq,J01,J12,J20,J10,J21,J02,smul_neg]
 module
lemma qLift_axis(i:Fin 3):qLift (axis i)=J i:=by fin_cases i <;>simp [qLift,axis]
lemma qLift_conj_axis(i:Fin 3):qLift (star (axis i))= -J i:=by
 fin_cases i <;>simp [qLift,axis,neg_smul]
#print axioms actual_spin_quaternion
#print axioms qLift_even
#print axioms qLift_real
#print axioms qLift_rotor
end AdS5CFT4.SUSY.IIBSpin.Cylinder
