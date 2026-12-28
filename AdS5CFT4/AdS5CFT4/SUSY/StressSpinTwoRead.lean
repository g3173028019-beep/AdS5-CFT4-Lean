import AdS5CFT4.SUSY.StressSpinTwoPackets
/-! Singlet spin-two projection of the actual four mixed
Poincare charges. The six polarized highest scalar seeds are
combined with physical exterior epsilon signs. All Q actions
are the original graded coproduct; the sparse integer K/R
readout below is an exact algebraic check of that state. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
structure Plan where
 i:Fin 4
 j:Fin 4
 k:Fin 4
 l:Fin 4
 z:ℤ
def plans:List Plan:=[⟨0,1,2,3,1⟩,⟨0,2,1,3,-1⟩,⟨0,3,1,2,1⟩,
 ⟨1,2,0,3,1⟩,⟨1,3,0,2,-1⟩,⟨2,3,0,1,1⟩]
def planSeed(q:Plan):STerm:=⟨q.z,(⟨0,0,{q.i,q.j}⟩,⟨0,0,{q.i,q.j}⟩)⟩
def planRaw(q:Plan):List STerm:=qCompile false q.l
 (qCompile false q.k (qCompile true q.j (qCompile true q.i [planSeed q])))
def planValue(q:Plan):DoubleFock:=oddTwo (Qbar 0 q.l)
 (oddTwo (Qbar 0 q.k) (oddTwo (Q 0 q.j) (oddTwo (Q 0 q.i) (val (planSeed q)))))
def actualSpinTwo:DoubleFock:=(plans.map planValue).sum
def spinTwoPacket:List STerm:=compressST (plans.flatMap planRaw)
lemma plan_sound(q:Plan):planValue q=eval (planRaw q):=by
 change oddTwo (chirQ false q.l) (oddTwo (chirQ false q.k)
  (oddTwo (chirQ true q.j) (oddTwo (chirQ true q.i) (val (planSeed q)))))=_
 have E:val (planSeed q)=eval [planSeed q]:=by simp [eval]
 rw [E,qCompile_sound,qCompile_sound,qCompile_sound,qCompile_sound]
 rfl
lemma plans_sound(ls:List Plan):(ls.map planValue).sum=eval (ls.flatMap planRaw):=by
 induction ls with
 | nil=>rfl
 | cons q ls ih=>simp only [List.map_cons,List.sum_cons,List.flatMap_cons,eval_append,plan_sound q,ih]
theorem spin_two_actual:actualSpinTwo=eval spinTwoPacket:=by
 rw [actualSpinTwo,plans_sound,spinTwoPacket,compressST_sound]
def kCol(c:Col):Col:=⟨c.a-1,c.b-1,c.f⟩
def kCoeff(c:Col):ℤ:=(c.a:ℤ)*c.b
lemma bo_k_col(c:Col):bo c-aStep 0-bStep 0=bo (kCol c):=by
 ext i;rcases i with i|i <;>fin_cases i <;>
 simp [bo,kCol,aStep,bStep,Finsupp.single_apply,Finsupp.add_apply,Finsupp.tsub_apply]
lemma bo_a(c:Col):bo c (.inl 0)=c.a:=by simp [bo,Finsupp.single_apply,Finsupp.add_apply]
lemma bo_b(c:Col):bo c (.inr 0)=c.b:=by simp [bo,Finsupp.single_apply,Finsupp.add_apply]
lemma bo_sub_a_b(c:Col):(bo c-aStep 0) (.inr 0)=c.b:=by simp [aStep,Finsupp.single_apply,Finsupp.tsub_apply,bo_b]
lemma actual_k00(c:Col):K 0 0 (st c)=(kCoeff c:ℂ) • st (kCol c):=by
 unfold K st co kCoeff
 rw [Module.End.mul_apply,annih_basis,bo_a,map_smul,annih_basis]
 change (c.a:ℂ) • (((bo c-aStep 0) (.inr 0):ℂ) • basis (bo c-aStep 0-bStep 0,c.f))=_
 rw [bo_sub_a_b,smul_smul,bo_k_col]
 push_cast
 rfl
lemma actual_k_other(c:Col)(i j:Fin 2)(h:¬(i=0∧j=0)):K i j (st c)=0:=by
 fin_cases i <;>fin_cases j
 · exact False.elim (h (by simp))
 all_goals
   simp [K,st,co,bo,Module.End.mul_apply,annih_basis,aStep,bStep,
     Finsupp.single_apply,Finsupp.add_apply,Finsupp.tsub_apply]
def kTerm(t:STerm):List STerm:=
 [⟨t.z*kCoeff t.p.1,(kCol t.p.1,t.p.2)⟩,⟨t.z*kCoeff t.p.2,(t.p.1,kCol t.p.2)⟩]
lemma kTerm_sound(t:STerm):doubleOp (K 0 0) (val t)=eval (kTerm t):=by
 unfold val db kTerm
 simp only [eval_cons,eval_nil,add_zero,map_smul,evenTwo_read,actual_k00,Int.cast_mul,
   smul_add,smul_smul,←TensorProduct.smul_tmul',TensorProduct.tmul_smul]
 simp [val,db,Int.cast_mul]
lemma kCompile_sound(ts:List STerm):doubleOp (K 0 0) (eval ts)=eval (ts.flatMap kTerm):=by
 induction ts with
 | nil=>simp [eval]
 | cons t l ih=>rw [eval_cons,map_add,kTerm_sound,ih,List.flatMap_cons,eval_append]
def rCol(a b:Fin 4)(c:Col):Col:=⟨c.a,c.b,Insert.insert a (c.f.erase b)⟩
def rCoeff(a b:Fin 4)(c:Col):ℤ:=
 if b∈c.f then signInt b (c.f.erase b)*signInt a (c.f.erase b) else 0
lemma actual_r_off(a b:Fin 4)(hne:a≠b)(c:Col):
 R a b (st c)=(rCoeff a b c:ℂ) • st (rCol a b c):=by
 unfold R st co rCol rCoeff
 rw [if_neg hne,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,Module.End.mul_apply]
 by_cases hb:b∈c.f
 · rw [if_pos hb,fAnnih_basis_present b _ _ hb,map_smul,fCreate_basis,smul_smul,actual_sign_int,actual_sign_int,Int.cast_mul]
   rfl
 · rw [if_neg hb,fAnnih_basis_absent b _ _ hb,map_zero,Int.cast_zero,zero_smul]
def rTerm(a b:Fin 4)(t:STerm):List STerm:=
 [⟨t.z*rCoeff a b t.p.1,(rCol a b t.p.1,t.p.2)⟩,
  ⟨t.z*rCoeff a b t.p.2,(t.p.1,rCol a b t.p.2)⟩]
lemma rTerm_sound(a b:Fin 4)(h:a≠b)(t:STerm):
 doubleOp (R a b) (val t)=eval (rTerm a b t):=by
 unfold val db rTerm
 simp only [eval_cons,eval_nil,add_zero,map_smul,evenTwo_read,actual_r_off a b h,Int.cast_mul,
   smul_add,smul_smul,←TensorProduct.smul_tmul',TensorProduct.tmul_smul]
 simp [val,db,Int.cast_mul]
lemma rCompile_sound(a b:Fin 4)(h:a≠b)(ts:List STerm):
 doubleOp (R a b) (eval ts)=eval (ts.flatMap (rTerm a b)):=by
 induction ts with
 | nil=>simp [eval]
 | cons t l ih=>rw [eval_cons,map_add,rTerm_sound a b h,ih,List.flatMap_cons,eval_append]
#print axioms spin_two_actual
#print axioms actual_k00
#print axioms kCompile_sound
#print axioms actual_r_off
#print axioms rCompile_sound
end AdS5CFT4.SUSY.Singleton.Stress
