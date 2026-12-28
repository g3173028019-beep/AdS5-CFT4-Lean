import AdS5CFT4.SUSY.StressSpinMaskGram
import AdS5CFT4.SUSY.DoubleQAdjointCasimir
/-! Actual graded cyclic and two local central constraints of
the mixed stress-tensor highest component, with the independently
measured SU(N) adjoint color Casimir. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential

def mOdd(c:MCol):Bool:=decide (maskCount c.f%2=1)
lemma mParity_pow(c:MCol):(-1:ℂ)^maskCount c.f=paritySign (mOdd c):=by
 rcases c with ⟨a,b,⟨w,x,y,z⟩⟩
 cases w <;>cases x <;>cases y <;>cases z <;>norm_num [maskCount,mOdd,paritySign]
lemma mParity_basis(c:MCol):parityOp (basis (mOcc c))=paritySign (mOdd c) • basis (mOcc c):=by
 rw [parity_read]
 change ((-1:ℂ)^(maskRead c.f).card) • basis (mOcc c)=_
 rw [mask_count_actual,mParity_pow]
def mSwapSign(p:MCP):ℤ:=if mOdd p.1 && mOdd p.2 then -1 else 1
lemma mSwapSign_actual(p:MCP):(mSwapSign p:ℂ)=swapSign (mOdd p.1) (mOdd p.2):=by
 unfold mSwapSign swapSign
 split <;>simp_all
def mSwapTerm(t:MTerm):MTerm:=⟨t.z*mSwapSign t.p,(t.p.2,t.p.1)⟩
lemma mSwapValue(t:MTerm):gradedSwap (mValue t)=mValue (mSwapTerm t):=by
 rw [mValue_basis,mValue_basis,map_smul,doubleBasis_read]
 change (t.z:ℂ) • gradedSwap (basis (mOcc t.p.1) ⊗ₜ[ℂ] basis (mOcc t.p.2))=_
 rw [gradedSwap_eigen _ _ _ _ (mParity_basis _) (mParity_basis _),smul_smul,←mSwapSign_actual]
 simp [mSwapTerm,mDoubleOcc,doubleBasis,Int.cast_mul]
theorem mSwap_sound(l:List MTerm):gradedSwap (mEval l)=mEval (l.map mSwapTerm):=by
 induction l with
 | nil=>simp [mEval_nil]
 | cons t l ih=>rw [mEval_cons,map_add,mSwapValue,ih,List.map_cons,mEval_cons]
def mNeg(t:MTerm):MTerm:=⟨-t.z,t.p⟩
lemma mEval_neg(l:List MTerm):mEval (l.map mNeg)=(-1:ℂ) • mEval l:=by
 induction l with
 | nil=>rw [List.map_nil,mEval_nil,smul_zero]
 | cons t l ih=>
   rw [List.map_cons,mEval_cons,mEval_cons,ih]
   have E:mValue (mNeg t)=(-1:ℂ) • mValue t:=by
     rw [mValue_basis,mValue_basis]
     change ((-t.z:ℤ):ℂ) • doubleBasis (mDoubleOcc t.p)= (-1:ℂ) • ((t.z:ℂ) • doubleBasis (mDoubleOcc t.p))
     rw [Int.cast_neg,smul_smul,neg_one_mul]
   rw [E,←smul_add]
set_option maxRecDepth 4096 in
lemma mCyclic_cert:mCompress (spinMaskClosed.map mSwapTerm++spinMaskClosed.map mNeg)=[]:=by decide +kernel
theorem spin_mask_cyclic:gradedSwap actualSpinTwo=actualSpinTwo:=by
 have E:=mCompress_sound (spinMaskClosed.map mSwapTerm++spinMaskClosed.map mNeg)
 rw [mCyclic_cert,mEval_nil,mEval_append,mEval_neg,←mSwap_sound] at E
 rw [spin_closed_value]
 have H:=congrArg (fun v:DoubleFock=>v+mEval spinMaskClosed) E
 change 0+mEval spinMaskClosed=(gradedSwap (mEval spinMaskClosed)+(-1:ℂ) • mEval spinMaskClosed)+mEval spinMaskClosed at H
 have cancelScalar (u:DoubleFock):(-1:ℂ) • u+u=0:=by
   calc _=(-1:ℂ) • u+(1:ℂ) • u:=by rw [one_smul]
        _=((-1:ℂ)+1) • u:=by rw [add_smul]
        _=0:=by norm_num
 rw [zero_add,add_assoc,cancelScalar,add_zero] at H
 exact H.symm
def mLegal(c:MCol):Bool:=decide (c.a+maskCount c.f=c.b+2)
set_option maxRecDepth 4096 in
lemma mLegal_cert:spinMaskClosed.all (fun t=>mLegal t.p.1 && mLegal t.p.2)=true:=by decide +kernel
lemma mLegal_mem(t:MTerm)(h:t∈spinMaskClosed):mLegal t.p.1=true∧mLegal t.p.2=true:=
 by
   have H:=List.all_eq_true.mp mLegal_cert t h
   simpa using H
lemma mOcc_legal(c:MCol)(h:mLegal c=true):central (basis (mOcc c))=0:=by
 rw [central_read]
 have H:c.a+maskCount c.f=c.b+2:=of_decide_eq_true h
 rw [(charge_zero_iff _ _).mpr (by
    simpa [mOcc,co,mColRead,bo,na,nb,legal,Fin.sum_univ_two,Finsupp.add_apply,Finsupp.single_apply,mask_count_actual] using H),zero_smul]
theorem spin_mask_central:cLeft actualSpinTwo=0∧cRight actualSpinTwo=0:=by
 constructor
 · suffices H:cLeft actualSpinTwo=(0:ℂ) • actualSpinTwo by simpa using H
   rw [spin_closed_value,mEval_packet]
   apply packet_eigen
   intro i
   rw [doubleBasis_read,cLeft_read]
   change central (basis (mOcc (spinMaskClosed.get i).p.1)) ⊗ₜ[ℂ] basis (mOcc (spinMaskClosed.get i).p.2)=_
   rw [mOcc_legal _ (mLegal_mem _ (List.get_mem _ _)).1,TensorProduct.zero_tmul,zero_smul]
 · suffices H:cRight actualSpinTwo=(0:ℂ) • actualSpinTwo by simpa using H
   rw [spin_closed_value,mEval_packet]
   apply packet_eigen
   intro i
   rw [doubleBasis_read,cRight_read]
   change basis (mOcc (spinMaskClosed.get i).p.1) ⊗ₜ[ℂ] central (basis (mOcc (spinMaskClosed.get i).p.2))=_
   rw [mOcc_legal _ (mLegal_mem _ (List.get_mem _ _)).2,TensorProduct.tmul_zero,zero_smul]
def colorSpinMask{N:ℕ}(hN:0<N):ColorDouble N:=actualSpinTwo ⊗ₜ[ℂ] adjCasimir hN
theorem color_spin_mask_physical{N:ℕ}(hN:0<N):colorPhysical (actualSU N) (colorSpinMask hN):=by
 refine ⟨?_,?_,?_,?_⟩
 · rw [colorSpinMask,letterLift_read,spin_mask_central.1,TensorProduct.zero_tmul]
 · rw [colorSpinMask,letterLift_read,spin_mask_central.2,TensorProduct.zero_tmul]
 · rw [colorSpinMask,totalSwap_read,spin_mask_cyclic,adjCasimir_swap]
 · intro g hg;rw [colorSpinMask,gaugeAct_read,adjCasimir_conj]
#print axioms spin_mask_cyclic
#print axioms spin_mask_central
#print axioms color_spin_mask_physical
end AdS5CFT4.SUSY.Singleton.Stress
