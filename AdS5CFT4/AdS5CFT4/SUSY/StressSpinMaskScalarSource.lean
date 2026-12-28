import AdS5CFT4.SUSY.StressSpinMaskGram
/-! Literal selected scalar stress-tensor component of the actual
four-Q descendant. The derivative jets are the original P00
translations. For a pair of complementary scalar polarizations,
the exact six coefficients reproduce the conformal scalar
improvement (-1/6) after cyclic color trace. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix
open scoped TensorProduct

def scalarMaskU:FMask:=⟨false,false,true,true⟩
def scalarMaskV:FMask:=⟨true,true,false,false⟩
def mScalarJet(m:FMask)(k:ℕ):Fock:=st (mColRead ⟨k,k,m⟩)
lemma mScalar_P(m:FMask)(k:ℕ):P 0 0 (mScalarJet m k)=mScalarJet m (k+1):=by
 unfold mScalarJet P st mColRead co
 rw [Module.End.mul_apply,create_basis,create_basis]
 rw [bo_addB ⟨k,k,maskRead m⟩ (maskRead m),
     bo_addA ⟨k,k+1,maskRead m⟩ (maskRead m)]

def stressScalarPair(s:Bool)(k:Fin 3):DoubleOcc:=
 if s then mDoubleOcc (⟨k.val,k.val,scalarMaskV⟩,⟨2-k.val,2-k.val,scalarMaskU⟩)
 else mDoubleOcc (⟨k.val,k.val,scalarMaskU⟩,⟨2-k.val,2-k.val,scalarMaskV⟩)
def stressScalarIndex(s:Bool)(k:Fin 3):Fin spinMaskClosed.length:=
 if s then ![⟨34,by decide⟩,⟨19,by decide⟩,⟨15,by decide⟩] k
 else ![⟨0,by decide⟩,⟨20,by decide⟩,⟨35,by decide⟩] k
lemma stressScalar_slot(s:Bool)(k:Fin 3):
 mSlots spinMaskClosed (stressScalarIndex s k)=stressScalarPair s k:=by
 cases s <;>fin_cases k <;>rfl
def stressScalarCoeff(k:Fin 3):ℂ:=![ -1,4,-1] k
lemma stressScalar_coeff(s:Bool)(k:Fin 3):
 mCoeffs spinMaskClosed (stressScalarIndex s k)=stressScalarCoeff k:=by
 cases s <;>fin_cases k <;>norm_num [mCoeffs,stressScalarIndex,stressScalarCoeff,spinMaskClosed]
theorem actual_stress_scalar_read(s:Bool)(k:Fin 3):
 doubleCoord (stressScalarPair s k) actualSpinTwo=stressScalarCoeff k:=by
 rw [spin_closed_value,mEval_packet,←stressScalar_slot,packet_coord _ (mSlots_inj _ spinMask_nodup),stressScalar_coeff]

theorem actual_scalar_P_squared(m n:FMask):
 doubleOp (P 0 0) (doubleOp (P 0 0) (mScalarJet m 0 ⊗ₜ[ℂ] mScalarJet n 0))=
 mScalarJet m 2 ⊗ₜ[ℂ] mScalarJet n 0+(2:ℂ) • (mScalarJet m 1 ⊗ₜ[ℂ] mScalarJet n 1)+
 mScalarJet m 0 ⊗ₜ[ℂ] mScalarJet n 2:=by
 simp only [evenTwo_read,map_add,mScalar_P]
 rw [two_smul]
 abel

def reverseJet(k:Fin 3):Fin 3:=2-k
def stressScalarTrace{N:ℕ}(X Y:Fin 3→Matrix (Fin N) (Fin N) ℂ)(w:DoubleFock):ℂ:=
 ∑k:Fin 3,(doubleCoord (stressScalarPair false k) w*(X k*Y (reverseJet k)).trace+
            doubleCoord (stressScalarPair true k) w*(Y k*X (reverseJet k)).trace)

theorem actual_scalar_trace_improvement{N:ℕ}(X Y:Fin 3→Matrix (Fin N) (Fin N) ℂ):
 stressScalarTrace X Y actualSpinTwo=
 12*((X 1*Y 1).trace-(1/6:ℂ)*((X 2*Y 0).trace+2*(X 1*Y 1).trace+(X 0*Y 2).trace)):=by
 unfold stressScalarTrace
 simp only [actual_stress_scalar_read,Fin.sum_univ_three]
 have R0:reverseJet 0=2:=rfl
 have R1:reverseJet 1=1:=rfl
 have R2:reverseJet 2=0:=rfl
 have C0:stressScalarCoeff 0= -1:=rfl
 have C1:stressScalarCoeff 1=4:=rfl
 have C2:stressScalarCoeff 2= -1:=rfl
 rw [R0,R1,R2,C0,C1,C2,Matrix.trace_mul_comm (Y 0) (X 2),
   Matrix.trace_mul_comm (Y 1) (X 1),Matrix.trace_mul_comm (Y 2) (X 0)]
 ring
#print axioms mScalar_P
#print axioms actual_stress_scalar_read
#print axioms actual_scalar_P_squared
#print axioms actual_scalar_trace_improvement
end AdS5CFT4.SUSY.Singleton.Stress
