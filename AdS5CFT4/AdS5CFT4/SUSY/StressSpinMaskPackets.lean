import AdS5CFT4.SUSY.StressSpinMaskFermion
/-! Sparse signed integer packets in computable mask coordinates.
All maps are transported to the original actual Col basis before
claiming any operator identity. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

structure MCol where
 a:ℕ
 b:ℕ
 f:FMask
deriving DecidableEq

def mColRead(c:MCol):Col:=⟨c.a,c.b,maskRead c.f⟩
abbrev MCP:=MCol×MCol
structure MTerm where
 z:ℤ
 p:MCP
deriving DecidableEq

def mTermRead(t:MTerm):STerm:=⟨t.z,(mColRead t.p.1,mColRead t.p.2)⟩
def mValue(t:MTerm):DoubleFock:=val (mTermRead t)
def mEval(ts:List MTerm):DoubleFock:=eval (ts.map mTermRead)
lemma mEval_nil:mEval []=0:=rfl
lemma mEval_cons(t:MTerm)(l:List MTerm):mEval (t::l)=mValue t+mEval l:=rfl
lemma mEval_append(ts us:List MTerm):mEval (ts++us)=mEval ts+mEval us:=by
 rw [mEval,List.map_append,eval_append];rfl

def mNextQ(s:Bool)(i:Fin 4)(c:MCol):MCol:=
 if s then ⟨c.a+1,c.b,maskSet c.f i false⟩ else ⟨c.a,c.b+1,maskSet c.f i true⟩
def mQCoeff(s:Bool)(i:Fin 4)(c:MCol):ℤ:=
 if s then if maskBit c.f i then maskSign i (maskSet c.f i false) else 0 else maskSign i c.f
def mParity(c:MCol):ℤ:=(-1)^maskCount c.f
lemma mNext_actual(s:Bool)(i:Fin 4)(c:MCol):
 mColRead (mNextQ s i c)=nextQ s i (mColRead c):=by
 cases s <;>simp [mNextQ,nextQ,mColRead,mask_erase,mask_insert]
lemma mCoeff_actual(s:Bool)(i:Fin 4)(c:MCol):
 mQCoeff s i c=qCoeff s i (mColRead c):=by
 cases s <;>simp [mQCoeff,qCoeff,mColRead,mask_mem,←mask_erase,mask_sign_actual]
lemma mParity_actual(c:MCol):mParity c=zParity (mColRead c):=by
 simp [mParity,zParity,mColRead,mask_count_actual]
def mQTerm(s:Bool)(i:Fin 4)(t:MTerm):List MTerm:=
 [⟨t.z*mQCoeff s i t.p.1,(mNextQ s i t.p.1,t.p.2)⟩,
  ⟨t.z*mParity t.p.1*mQCoeff s i t.p.2,(t.p.1,mNextQ s i t.p.2)⟩]
lemma mQTerm_actual(s:Bool)(i:Fin 4)(t:MTerm):
 (mQTerm s i t).map mTermRead=qTerm s i (mTermRead t):=by
 simp [mQTerm,mTermRead,qTerm,mNext_actual,mCoeff_actual,mParity_actual]
def mQCompile(s:Bool)(i:Fin 4)(ts:List MTerm):List MTerm:=ts.flatMap (mQTerm s i)
theorem mQCompile_sound(s:Bool)(i:Fin 4)(ts:List MTerm):
 oddTwo (chirQ s i) (mEval ts)=mEval (mQCompile s i ts):=by
 unfold mEval
 rw [qCompile_sound]
 congr 1
 simp [qCompile,mQCompile,List.map_flatMap,List.flatMap_map,Function.comp_def,mQTerm_actual]

def mPush(t:MTerm):List MTerm→List MTerm
 | []=>if t.z=0 then [] else [t]
 | u::l=>if t.p=u.p then
    if t.z+u.z=0 then l else ⟨t.z+u.z,u.p⟩::l
   else u::mPush t l
def mCompress(ts:List MTerm):List MTerm:=ts.foldr mPush []
lemma mPush_sound(t:MTerm)(ts:List MTerm):mEval (mPush t ts)=mValue t+mEval ts:=by
 induction ts with
 | nil=>by_cases h:t.z=0 <;>simp [mPush,h,mValue,mTermRead,val,mEval,eval]
 | cons u l ih=>
    by_cases h:t.p=u.p
    · by_cases hz:t.z+u.z=0
      · rw [mPush,if_pos h,if_pos hz,mEval_cons,mValue,mValue,mTermRead,mTermRead,val,val,h,←add_assoc,←add_smul]
        have J:(t.z:ℂ)+(u.z:ℂ)=0:=by exact_mod_cast hz
        rw [J,zero_smul,zero_add]
      · rw [mPush,if_pos h,if_neg hz,mEval_cons,mEval_cons,mValue,mValue,mValue,mTermRead,mTermRead,mTermRead,val,val,val,h,Int.cast_add,add_smul]
        abel
    · simp [mPush,h,mEval_cons,ih]
      abel
theorem mCompress_sound(ts:List MTerm):mEval (mCompress ts)=mEval ts:=by
 induction ts with
 | nil=>rfl
 | cons t l ih=>change mEval (mPush t (mCompress l))=_
                rw [mPush_sound,ih,mEval_cons]
#print axioms mQCompile_sound
#print axioms mCompress_sound
end AdS5CFT4.SUSY.Singleton.Stress
