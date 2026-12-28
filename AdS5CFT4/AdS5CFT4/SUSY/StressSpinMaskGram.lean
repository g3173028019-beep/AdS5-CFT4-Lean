import AdS5CFT4.SUSY.StressSpinMaskCertificate
import AdS5CFT4.SUSY.DoubleFockFinitePacket
/-! Exact physical Bargmann norm of the four-Q singlet. The
integer norm certificate is transported through injective actual
occupation coordinates with factorial weights, not an assigned
norm on the sparse words. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

lemma mMask_inj:Function.Injective maskRead:=by
 intro m n H
 have E(i:Fin 4):maskBit m i=maskBit n i:=by
   rw [Bool.eq_iff_iff,←mask_mem,←mask_mem,H]
 cases m;cases n
 have E0:=E 0;have E1:=E 1;have E2:=E 2;have E3:=E 3
 simp [maskBit] at E0 E1 E2 E3
 simp_all
def mOcc(c:MCol):Occupation:=co (mColRead c)
def mDoubleOcc(p:MCP):DoubleOcc:=(mOcc p.1,mOcc p.2)
lemma mOcc_inj:Function.Injective mOcc:=by
 intro c d H
 have Ha:=congrArg (fun p:Occupation=>p.1 (.inl 0)) H
 have Hb:=congrArg (fun p:Occupation=>p.1 (.inr 0)) H
 have Hf:=congrArg Prod.snd H
 change bo (mColRead c) (.inl 0)=bo (mColRead d) (.inl 0) at Ha
 change bo (mColRead c) (.inr 0)=bo (mColRead d) (.inr 0) at Hb
 rw [bo_a,bo_a] at Ha
 rw [bo_b,bo_b] at Hb
 change maskRead c.f=maskRead d.f at Hf
 have Hf':c.f=d.f:=mMask_inj Hf
 cases c;cases d
 simp_all [mColRead]
lemma mDoubleOcc_inj:Function.Injective mDoubleOcc:=by
 intro p q E
 exact Prod.ext (mOcc_inj (congrArg Prod.fst E)) (mOcc_inj (congrArg Prod.snd E))
lemma mValue_basis(t:MTerm):mValue t=(t.z:ℂ) • doubleBasis (mDoubleOcc t.p):=by
 simp [mValue,mTermRead,val,db,st,mDoubleOcc,mOcc,doubleBasis]

def mSlots(l:List MTerm)(i:Fin l.length):DoubleOcc:=mDoubleOcc (l.get i).p
def mCoeffs(l:List MTerm)(i:Fin l.length):ℂ:=(l.get i).z
lemma mEval_packet(l:List MTerm):mEval l=packet (mSlots l) (mCoeffs l):=by
 have L:l.map mValue=List.ofFn (fun i:Fin l.length=>mValue (l.get i)):=by
   change l.map mValue=List.ofFn (mValue ∘ l.get)
   rw [←List.map_ofFn,List.ofFn_get]
 unfold mEval eval
 rw [List.map_map]
 change (l.map mValue).sum=_
 rw [L,List.sum_ofFn]
 simp only [mValue_basis,packet,mSlots,mCoeffs]
lemma mSlots_inj(l:List MTerm)(h:(l.map MTerm.p).Nodup):Function.Injective (mSlots l):=by
 intro i j E
 have H:mDoubleOcc (l.get i).p=mDoubleOcc (l.get j).p:=E
 have I:=mDoubleOcc_inj H
 have T:(l.map MTerm.p).get ⟨i.val,by simpa using i.isLt⟩=
        (l.map MTerm.p).get ⟨j.val,by simpa using j.isLt⟩:=by simpa using I
 have F:=List.nodup_iff_injective_get.mp h T
 exact Fin.ext (congrArg (fun x:Fin (l.map MTerm.p).length=>x.val) F)
lemma mOcc_weight(c:MCol):gramWeight (mOcc c)=(c.a.factorial:ℝ)*(c.b.factorial:ℝ):=by
 simp [mOcc,co,gramWeight,mColRead,bo,Fintype.prod_sum_type,Fin.prod_univ_two,Finsupp.add_apply,Finsupp.single_apply]

def mNormTerm(t:MTerm):ℤ:=
 ((t.p.1.a.factorial:ℤ)*t.p.1.b.factorial)*((t.p.2.a.factorial:ℤ)*t.p.2.b.factorial)*(t.z*t.z)
lemma mNormTerm_actual(t:MTerm):
 doubleWeight (mDoubleOcc t.p)*Complex.normSq (t.z:ℂ)=(mNormTerm t:ℝ):=by
 rw [doubleWeight,Complex.normSq_intCast]
 simp only [mDoubleOcc,mOcc_weight,mNormTerm,Int.cast_mul,Int.cast_natCast]
theorem mMeasuredNorm(l:List MTerm)(h:(l.map MTerm.p).Nodup):
 (doubleGram (mEval l) (mEval l)).re=((l.map mNormTerm).sum:ℝ):=by
 rw [mEval_packet,packet_norm _ (mSlots_inj l h)]
 simp only [mSlots,mCoeffs,mNormTerm_actual]
 have E:l.map (fun t=>(mNormTerm t:ℝ))=
    List.ofFn (fun i:Fin l.length=>(mNormTerm (l.get i):ℝ)):=by
    change l.map (fun t=>(mNormTerm t:ℝ))=
      List.ofFn ((fun t:MTerm=>(mNormTerm t:ℝ)) ∘ l.get)
    rw [←List.map_ofFn,List.ofFn_get]
 rw [←List.sum_ofFn,←E]
 simp [List.map_map,Function.comp_def]
set_option maxRecDepth 4096 in
lemma spinMask_nodup:(spinMaskClosed.map MTerm.p).Nodup:=by decide +kernel
set_option maxRecDepth 4096 in
lemma spinMask_norm_cert:(spinMaskClosed.map mNormTerm).sum=720:=by decide +kernel
theorem actual_spin_mask_norm:(doubleGram actualSpinTwo actualSpinTwo).re=720:=by
 rw [spin_closed_value,mMeasuredNorm _ spinMask_nodup,spinMask_norm_cert]
 norm_num
theorem actual_spin_mask_nonzero:actualSpinTwo≠0:=by
 intro H
 have E:=actual_spin_mask_norm
 rw [H] at E
 simp [doubleGram] at E
#print axioms mMeasuredNorm
#print axioms actual_spin_mask_norm
#print axioms actual_spin_mask_nonzero
end AdS5CFT4.SUSY.Singleton.Stress
