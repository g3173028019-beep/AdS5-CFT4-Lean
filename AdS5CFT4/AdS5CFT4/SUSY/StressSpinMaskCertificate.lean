import AdS5CFT4.SUSY.StressSpinMaskRead
/-! Explicit closed integer packet. Kernel certificates compare it
with the real graded four-Q construction, then check actual
K and off-diagonal R cancellations. No external evaluator is
trusted: the closed packet is accepted only via ordinary decide. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
def spinMaskClosed:List MTerm:=[
  ⟨-1,(⟨0,0,⟨false,false,true,true⟩⟩,⟨2,2,⟨true,true,false,false⟩⟩)⟩,
  ⟨3,(⟨0,1,⟨false,true,true,true⟩⟩,⟨2,1,⟨true,false,false,false⟩⟩)⟩,
  ⟨-3,(⟨0,1,⟨true,false,true,true⟩⟩,⟨2,1,⟨false,true,false,false⟩⟩)⟩,
  ⟨-6,(⟨0,2,⟨true,true,true,true⟩⟩,⟨2,0,⟨false,false,false,false⟩⟩)⟩,
  ⟨3,(⟨1,0,⟨false,false,true,false⟩⟩,⟨1,2,⟨true,true,false,true⟩⟩)⟩,
  ⟨4,(⟨1,1,⟨false,true,true,false⟩⟩,⟨1,1,⟨true,false,false,true⟩⟩)⟩,
  ⟨-4,(⟨1,1,⟨true,false,true,false⟩⟩,⟨1,1,⟨false,true,false,true⟩⟩)⟩,
  ⟨3,(⟨1,2,⟨true,true,true,false⟩⟩,⟨1,0,⟨false,false,false,true⟩⟩)⟩,
  ⟨-3,(⟨1,0,⟨false,false,false,true⟩⟩,⟨1,2,⟨true,true,true,false⟩⟩)⟩,
  ⟨-4,(⟨1,1,⟨false,true,false,true⟩⟩,⟨1,1,⟨true,false,true,false⟩⟩)⟩,
  ⟨4,(⟨1,1,⟨true,false,false,true⟩⟩,⟨1,1,⟨false,true,true,false⟩⟩)⟩,
  ⟨-3,(⟨1,2,⟨true,true,false,true⟩⟩,⟨1,0,⟨false,false,true,false⟩⟩)⟩,
  ⟨-6,(⟨2,0,⟨false,false,false,false⟩⟩,⟨0,2,⟨true,true,true,true⟩⟩)⟩,
  ⟨3,(⟨2,1,⟨false,true,false,false⟩⟩,⟨0,1,⟨true,false,true,true⟩⟩)⟩,
  ⟨-3,(⟨2,1,⟨true,false,false,false⟩⟩,⟨0,1,⟨false,true,true,true⟩⟩)⟩,
  ⟨-1,(⟨2,2,⟨true,true,false,false⟩⟩,⟨0,0,⟨false,false,true,true⟩⟩)⟩,
  ⟨1,(⟨0,0,⟨false,true,false,true⟩⟩,⟨2,2,⟨true,false,true,false⟩⟩)⟩,
  ⟨3,(⟨0,1,⟨true,true,false,true⟩⟩,⟨2,1,⟨false,false,true,false⟩⟩)⟩,
  ⟨-3,(⟨1,0,⟨false,true,false,false⟩⟩,⟨1,2,⟨true,false,true,true⟩⟩)⟩,
  ⟨4,(⟨1,1,⟨true,true,false,false⟩⟩,⟨1,1,⟨false,false,true,true⟩⟩)⟩,
  ⟨4,(⟨1,1,⟨false,false,true,true⟩⟩,⟨1,1,⟨true,true,false,false⟩⟩)⟩,
  ⟨3,(⟨1,2,⟨true,false,true,true⟩⟩,⟨1,0,⟨false,true,false,false⟩⟩)⟩,
  ⟨-3,(⟨2,1,⟨false,false,true,false⟩⟩,⟨0,1,⟨true,true,false,true⟩⟩)⟩,
  ⟨1,(⟨2,2,⟨true,false,true,false⟩⟩,⟨0,0,⟨false,true,false,true⟩⟩)⟩,
  ⟨-1,(⟨0,0,⟨false,true,true,false⟩⟩,⟨2,2,⟨true,false,false,true⟩⟩)⟩,
  ⟨-3,(⟨0,1,⟨true,true,true,false⟩⟩,⟨2,1,⟨false,false,false,true⟩⟩)⟩,
  ⟨3,(⟨2,1,⟨false,false,false,true⟩⟩,⟨0,1,⟨true,true,true,false⟩⟩)⟩,
  ⟨-1,(⟨2,2,⟨true,false,false,true⟩⟩,⟨0,0,⟨false,true,true,false⟩⟩)⟩,
  ⟨-1,(⟨0,0,⟨true,false,false,true⟩⟩,⟨2,2,⟨false,true,true,false⟩⟩)⟩,
  ⟨3,(⟨1,0,⟨true,false,false,false⟩⟩,⟨1,2,⟨false,true,true,true⟩⟩)⟩,
  ⟨-3,(⟨1,2,⟨false,true,true,true⟩⟩,⟨1,0,⟨true,false,false,false⟩⟩)⟩,
  ⟨-1,(⟨2,2,⟨false,true,true,false⟩⟩,⟨0,0,⟨true,false,false,true⟩⟩)⟩,
  ⟨1,(⟨0,0,⟨true,false,true,false⟩⟩,⟨2,2,⟨false,true,false,true⟩⟩)⟩,
  ⟨1,(⟨2,2,⟨false,true,false,true⟩⟩,⟨0,0,⟨true,false,true,false⟩⟩)⟩,
  ⟨-1,(⟨0,0,⟨true,true,false,false⟩⟩,⟨2,2,⟨false,false,true,true⟩⟩)⟩,
  ⟨-1,(⟨2,2,⟨false,false,true,true⟩⟩,⟨0,0,⟨true,true,false,false⟩⟩)⟩]
set_option maxRecDepth 4096 in
theorem actual_spin_closed:mSpinPacket=spinMaskClosed:=by decide +kernel
theorem spin_closed_value:actualSpinTwo=mEval spinMaskClosed:=by
 rw [mSpin_actual,actual_spin_closed]
set_option maxRecDepth 4096 in
lemma spin_mask_K_cert:mCompress (spinMaskClosed.flatMap mKTerm)=[]:=by decide +kernel
theorem actual_spin_K00:doubleOp (K 0 0) actualSpinTwo=0:=by
 rw [spin_closed_value,mK_sound,←mCompress_sound,spin_mask_K_cert,mEval_nil]
theorem spin_mask_K_other(i j:Fin 2)(h:¬(i=0∧j=0)):
    doubleOp (K i j) actualSpinTwo=0:=by
 rw [spin_closed_value]
 induction spinMaskClosed with
 | nil=>simp [mEval_nil]
 | cons t l ih=>
   rw [mEval_cons,map_add,ih,add_zero]
   simp [mValue,mTermRead,val,db,evenTwo_read,actual_k_other _ _ _ h]
theorem spin_mask_K(i j:Fin 2):doubleOp (K i j) actualSpinTwo=0:=by
 by_cases h:i=0∧j=0
 · obtain ⟨rfl,rfl⟩:=h;exact actual_spin_K00
 · exact spin_mask_K_other i j h
set_option maxRecDepth 4096 in
lemma spin_mask_R_cert(a b:Fin 4)(h:a≠b):
    mCompress (spinMaskClosed.flatMap (mRTerm a b))=[]:=by
 fin_cases a <;>fin_cases b <;>first | contradiction | decide +kernel
theorem spin_mask_Roff(a b:Fin 4)(h:a≠b):doubleOp (R a b) actualSpinTwo=0:=by
 rw [spin_closed_value,mR_sound a b h,←mCompress_sound,spin_mask_R_cert a b h,mEval_nil]
#print axioms actual_spin_closed
#print axioms spin_mask_K
#print axioms spin_mask_Roff
end AdS5CFT4.SUSY.Singleton.Stress
