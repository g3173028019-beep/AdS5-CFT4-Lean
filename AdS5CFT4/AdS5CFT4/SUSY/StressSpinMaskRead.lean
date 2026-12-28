import AdS5CFT4.SUSY.StressSpinMaskPackets
import AdS5CFT4.SUSY.StressSpinTwoRead
/-! The original six epsilon-polarized stress scalar seeds and
their actual four mixed Q's are evaluated in the computable
mask packet. K and R actions are also literally lifted from
the already checked physical oscillator maps. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

def mPlanSeed(q:Plan):MTerm:=⟨q.z,(⟨0,0,maskPair q.i q.j⟩,⟨0,0,maskPair q.i q.j⟩)⟩
lemma mSeed_read(q:Plan):mTermRead (mPlanSeed q)=planSeed q:=by
 simp [mTermRead,mPlanSeed,mColRead,mask_pair_actual,planSeed]
 ext a; simp [or_comm]
def mPlanRaw(q:Plan):List MTerm:=
 mQCompile false q.l (mQCompile false q.k (mQCompile true q.j (mQCompile true q.i [mPlanSeed q])))
lemma mPlan_sound(q:Plan):planValue q=mEval (mPlanRaw q):=by
 change oddTwo (chirQ false q.l) (oddTwo (chirQ false q.k)
  (oddTwo (chirQ true q.j) (oddTwo (chirQ true q.i) (val (planSeed q)))))=_
 have E:val (planSeed q)=mEval [mPlanSeed q]:=by simp [mEval,eval,mSeed_read]
 rw [E,mQCompile_sound,mQCompile_sound,mQCompile_sound,mQCompile_sound]
 rfl
lemma mPlans_sound(ls:List Plan):(ls.map planValue).sum=mEval (ls.flatMap mPlanRaw):=by
 induction ls with
 | nil=>rfl
 | cons q ls ih=>simp only [List.map_cons,List.sum_cons,List.flatMap_cons,mEval_append,mPlan_sound q,ih]
def mSpinPacket:List MTerm:=mCompress (plans.flatMap mPlanRaw)
theorem mSpin_actual:actualSpinTwo=mEval mSpinPacket:=by
 rw [actualSpinTwo,mPlans_sound,mSpinPacket,mCompress_sound]

def mKCol(c:MCol):MCol:=⟨c.a-1,c.b-1,c.f⟩
def mKCoeff(c:MCol):ℤ:=(c.a:ℤ)*c.b
def mKTerm(t:MTerm):List MTerm:=
 [⟨t.z*mKCoeff t.p.1,(mKCol t.p.1,t.p.2)⟩,⟨t.z*mKCoeff t.p.2,(t.p.1,mKCol t.p.2)⟩]
lemma mKTerm_actual(t:MTerm):(mKTerm t).map mTermRead=kTerm (mTermRead t):=by
 simp [mKTerm,mTermRead,kTerm,mKCol,mKCoeff,mColRead,kCol,kCoeff]
theorem mK_sound(ts:List MTerm):doubleOp (K 0 0) (mEval ts)=mEval (ts.flatMap mKTerm):=by
 unfold mEval
 rw [kCompile_sound]
 congr 1
 simp [List.map_flatMap,List.flatMap_map,Function.comp_def,mKTerm_actual]

def mRCol(a b:Fin 4)(c:MCol):MCol:=⟨c.a,c.b,maskSet (maskSet c.f b false) a true⟩
def mRCoeff(a b:Fin 4)(c:MCol):ℤ:=
 if maskBit c.f b then maskSign b (maskSet c.f b false)*maskSign a (maskSet c.f b false) else 0
lemma mRCol_actual(a b:Fin 4)(c:MCol):
 mColRead (mRCol a b c)=rCol a b (mColRead c):=by
 simp [mColRead,mRCol,rCol,mask_erase,mask_insert]
lemma mRCoeff_actual(a b:Fin 4)(c:MCol):mRCoeff a b c=rCoeff a b (mColRead c):=by
 simp [mRCoeff,rCoeff,mColRead,mask_mem,←mask_erase,mask_sign_actual]
def mRTerm(a b:Fin 4)(t:MTerm):List MTerm:=
 [⟨t.z*mRCoeff a b t.p.1,(mRCol a b t.p.1,t.p.2)⟩,
  ⟨t.z*mRCoeff a b t.p.2,(t.p.1,mRCol a b t.p.2)⟩]
lemma mRTerm_actual(a b:Fin 4)(t:MTerm):(mRTerm a b t).map mTermRead=rTerm a b (mTermRead t):=by
 simp [mRTerm,mTermRead,rTerm,mRCol_actual,mRCoeff_actual]
theorem mR_sound(a b:Fin 4)(h:a≠b)(ts:List MTerm):
 doubleOp (R a b) (mEval ts)=mEval (ts.flatMap (mRTerm a b)):=by
 unfold mEval
 rw [rCompile_sound a b h]
 congr 1
 simp [List.map_flatMap,List.flatMap_map,Function.comp_def,mRTerm_actual]

#print axioms mSpin_actual
#print axioms mK_sound
#print axioms mR_sound
end AdS5CFT4.SUSY.Singleton.Stress
