import AdS5CFT4.SUSY.StressFermionSigns
import AdS5CFT4.SUSY.StressChiralTenWeights
/-! Sparse integer packets for actual collinear doubleton
states. The packet operation is checked against the original
graded Q coproduct on arbitrary occupations in this collinear
subspace; computational certificates use the proved integer
fermion signs, not a substitute supercharge model. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential (parityOp parity_read)
structure Col where
 a:ℕ
 b:ℕ
 f:Finset (Fin 4)
deriving DecidableEq
def bo(c:Col):BI→₀ℕ:=Finsupp.single (.inl 0) c.a+Finsupp.single (.inr 0) c.b
def co(c:Col):Occupation:=(bo c,c.f)
def st(c:Col):Fock:=basis (co c)
abbrev CP:=Col×Col
def db(p:CP):DoubleFock:=st p.1 ⊗ₜ[ℂ] st p.2
structure STerm where
 z:ℤ
 p:CP
deriving DecidableEq
def val(t:STerm):DoubleFock:=(t.z:ℂ) • db t.p
def eval(ts:List STerm):DoubleFock:=(ts.map val).sum
lemma eval_nil:eval []=0:=rfl
lemma eval_cons(t:STerm)(ts:List STerm):eval (t::ts)=val t+eval ts:=rfl
lemma eval_append(ts us:List STerm):eval (ts++us)=eval ts+eval us:=by simp [eval,List.sum_append]
def pushTerm(t:STerm):List STerm→List STerm
 | []=>if t.z=0 then [] else [t]
 | u::l=>if t.p=u.p then
   let c:=t.z+u.z
   if c=0 then l else ⟨c,u.p⟩::l
   else u::pushTerm t l
def compressST(ts:List STerm):List STerm:=ts.foldr pushTerm []
lemma pushTerm_sound(t:STerm)(ts:List STerm):eval (pushTerm t ts)=val t+eval ts:=by
 induction ts with
 | nil=>by_cases h:t.z=0 <;>simp [pushTerm,h,val,eval]
 | cons u l ih=>
   by_cases h:t.p=u.p
   · by_cases hz:t.z+u.z=0
     · rw [pushTerm,if_pos h,if_pos hz,eval_cons,val,val,h,←add_assoc,←add_smul]
       have J:(t.z:ℂ)+(u.z:ℂ)=0:=by exact_mod_cast hz
       rw [J,zero_smul,zero_add]
     · rw [pushTerm,if_pos h,if_neg hz,eval_cons,eval_cons,val,val,val,h,Int.cast_add,add_smul]
       abel
   · simp [pushTerm,h,eval_cons,ih]
     abel
theorem compressST_sound(ts:List STerm):eval (compressST ts)=eval ts:=by
 induction ts with
 | nil=>rfl
 | cons t l ih=>change eval (pushTerm t (compressST l))=_
                rw [pushTerm_sound,ih,eval_cons]
def chirQ(s:Bool)(i:Fin 4):Op:=if s then Q 0 i else Qbar 0 i
def nextQ(s:Bool)(i:Fin 4)(c:Col):Col:=
 if s then ⟨c.a+1,c.b,c.f.erase i⟩ else ⟨c.a,c.b+1,Insert.insert i c.f⟩
def qCoeff(s:Bool)(i:Fin 4)(c:Col):ℤ:=
 if s then if i∈c.f then signInt i (c.f.erase i) else 0 else signInt i c.f
def zParity(c:Col):ℤ:=(-1)^c.f.card
lemma bo_addA(c:Col)(s:Finset (Fin 4)):bo c+Finsupp.single (.inl 0) 1=bo ⟨c.a+1,c.b,s⟩:=by
 ext i;rcases i with i|i <;>fin_cases i <;>
 simp [bo,aStep,Finsupp.single_apply,Finsupp.add_apply]
lemma bo_addB(c:Col)(s:Finset (Fin 4)):bo c+Finsupp.single (.inr 0) 1=bo ⟨c.a,c.b+1,s⟩:=by
 ext i;rcases i with i|i <;>fin_cases i <;>
 simp [bo,bStep,Finsupp.single_apply,Finsupp.add_apply]
lemma actual_q_read(s:Bool)(i:Fin 4)(c:Col):
 chirQ s i (st c)=(qCoeff s i c:ℂ) • st (nextQ s i c):=by
 cases s
 · change Qbar 0 i (basis (bo c,c.f))=(signInt i c.f:ℂ) • basis (bo ⟨c.a,c.b+1,Insert.insert i c.f⟩,Insert.insert i c.f)
   unfold Qbar
   rw [Module.End.mul_apply,fCreate_basis,map_smul,create_basis,actual_sign_int,bo_addB]
 · change Q 0 i (basis (bo c,c.f))=((if i∈c.f then signInt i (c.f.erase i) else 0:ℤ):ℂ) •
      basis (bo ⟨c.a+1,c.b,c.f.erase i⟩,c.f.erase i)
   by_cases h:i∈c.f
   · rw [if_pos h,Q,Module.End.mul_apply,fAnnih_basis_present i _ _ h,map_smul,create_basis,actual_sign_int,bo_addA]
   · rw [if_neg h,Q,Module.End.mul_apply,fAnnih_basis_absent i _ _ h,map_zero,Int.cast_zero,zero_smul]
lemma actual_parity(c:Col):parityOp (st c)=(zParity c:ℂ) • st c:=by
 unfold st co zParity
 rw [parity_read]
 push_cast
 rfl
def qTerm(s:Bool)(i:Fin 4)(t:STerm):List STerm:=
 [⟨t.z*qCoeff s i t.p.1,(nextQ s i t.p.1,t.p.2)⟩,
  ⟨t.z*zParity t.p.1*qCoeff s i t.p.2,(t.p.1,nextQ s i t.p.2)⟩]
def qCompile(s:Bool)(i:Fin 4)(ts:List STerm):List STerm:=ts.flatMap (qTerm s i)
lemma qTerm_sound(s:Bool)(i:Fin 4)(t:STerm):
 oddTwo (chirQ s i) (val t)=eval (qTerm s i t):=by
 unfold val qTerm db
 simp only [eval_cons,eval_nil,add_zero,map_smul,oddTwo_read,actual_q_read,actual_parity,Int.cast_mul,
   smul_add,smul_smul,←TensorProduct.smul_tmul',TensorProduct.tmul_smul]
 simp [val,db,Int.cast_mul,mul_assoc,mul_left_comm,mul_comm]
theorem qCompile_sound(s:Bool)(i:Fin 4)(ts:List STerm):
 oddTwo (chirQ s i) (eval ts)=eval (qCompile s i ts):=by
 induction ts with
 | nil=>simp [eval,qCompile]
 | cons t l ih=>
  rw [eval_cons,map_add,qTerm_sound,ih]
  simp [qCompile,List.flatMap_cons,eval_append]
#print axioms compressST_sound
#print axioms actual_q_read
#print axioms qCompile_sound
end AdS5CFT4.SUSY.Singleton.Stress
