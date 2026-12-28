import AdS5CFT4.SUSY.StressSpinMaskCertificate
/-! Four actual bosonic occupation counts (both Lorentz spinor
components) with the already checked exterior label mask.
Transport the genuine translation P and Lorentz lowering to
signed integer packets for an exact stress divergence read. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

structure FCol where
 a0:ℕ
 a1:ℕ
 b0:ℕ
 b1:ℕ
 f:FMask
deriving DecidableEq

def fullBo(c:FCol):BI→₀ℕ:=
 Finsupp.single (.inl 0) c.a0+Finsupp.single (.inl 1) c.a1+
 Finsupp.single (.inr 0) c.b0+Finsupp.single (.inr 1) c.b1
def fullCount(c:FCol)(i:BI):ℕ:=
 match i with
 | .inl a=>if a=0 then c.a0 else c.a1
 | .inr a=>if a=0 then c.b0 else c.b1
def fullInc(c:FCol)(i:BI):FCol:=
 match i with
 | .inl a=>if a=0 then {c with a0:=c.a0+1} else {c with a1:=c.a1+1}
 | .inr a=>if a=0 then {c with b0:=c.b0+1} else {c with b1:=c.b1+1}
def fullDec(c:FCol)(i:BI):FCol:=
 match i with
 | .inl a=>if a=0 then {c with a0:=c.a0-1} else {c with a1:=c.a1-1}
 | .inr a=>if a=0 then {c with b0:=c.b0-1} else {c with b1:=c.b1-1}
def fullState(c:FCol):Fock:=basis (fullBo c,maskRead c.f)
lemma full_count(c:FCol)(i:BI):fullBo c i=fullCount c i:=by
 rcases i with a|a <;>fin_cases a <;>simp [fullBo,fullCount,Finsupp.add_apply,Finsupp.single_apply]
lemma full_inc(c:FCol)(i:BI):fullBo (fullInc c i)=fullBo c+Finsupp.single i 1:=by
 ext j
 rcases i with a|a <;>fin_cases a <;>rcases j with b|b <;>fin_cases b <;>
   simp [fullInc,fullBo,Finsupp.add_apply,Finsupp.single_apply]
lemma full_dec(c:FCol)(i:BI):fullBo (fullDec c i)=fullBo c-Finsupp.single i 1:=by
 ext j
 rcases i with a|a <;>fin_cases a <;>rcases j with b|b <;>fin_cases b <;>
   simp [fullDec,fullBo,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]
lemma full_inc_mask(c:FCol)(i:BI):(fullInc c i).f=c.f:=by
 rcases i with a|a <;>fin_cases a <;>rfl
lemma full_dec_mask(c:FCol)(i:BI):(fullDec c i).f=c.f:=by
 rcases i with a|a <;>fin_cases a <;>rfl
lemma full_create(c:FCol)(i:BI):bCreate i (fullState c)=fullState (fullInc c i):=by
 rw [fullState,create_basis,←full_inc,←full_inc_mask c i]
 rfl
lemma full_annih(c:FCol)(i:BI):bAnnih i (fullState c)=(fullCount c i:ℂ) • fullState (fullDec c i):=by
 rw [fullState,annih_basis,full_count,←full_dec,←full_dec_mask c i]
 rfl

def fullP(c:FCol)(i j:Fin 2):FCol:=fullInc (fullInc c (.inr j)) (.inl i)
def spinLower(a:Bool):Op:=
 let i:BI:=if a then .inl 0 else .inr 0
 let j:BI:=if a then .inl 1 else .inr 1
 bCreate j*bAnnih i
def fullL(c:FCol)(a:Bool):FCol:=
 fullInc (fullDec c (if a then .inl 0 else .inr 0)) (if a then .inl 1 else .inr 1)
def fullLCoeff(c:FCol)(a:Bool):ℤ:=
 fullCount c (if a then .inl 0 else .inr 0)
theorem full_P_actual(c:FCol)(i j:Fin 2):P i j (fullState c)=fullState (fullP c i j):=by
 rw [P,Module.End.mul_apply,full_create,full_create,fullP]
theorem full_L_actual(c:FCol)(a:Bool):spinLower a (fullState c)=(fullLCoeff c a:ℂ) • fullState (fullL c a):=by
 unfold spinLower
 simp only [Module.End.mul_apply,full_annih,map_smul,full_create,fullLCoeff,Int.cast_natCast,fullL]

def fullEmbed(c:MCol):FCol:=⟨c.a,0,c.b,0,c.f⟩
lemma full_embed_actual(c:MCol):fullState (fullEmbed c)=st (mColRead c):=by
 simp [fullState,fullEmbed,mColRead,fullBo,st,co,bo]
abbrev FullPair:=FCol×FCol
structure FullTerm where
 z:ℤ
 p:FullPair
deriving DecidableEq

def fullVal(t:FullTerm):DoubleFock:=(t.z:ℂ) • (fullState t.p.1 ⊗ₜ[ℂ] fullState t.p.2)
def fullEval(l:List FullTerm):DoubleFock:=(l.map fullVal).sum
def fullTermEmbed(t:MTerm):FullTerm:=⟨t.z,(fullEmbed t.p.1,fullEmbed t.p.2)⟩
lemma fullVal_embed(t:MTerm):fullVal (fullTermEmbed t)=mValue t:=by
 simp [fullVal,fullTermEmbed,full_embed_actual,mValue,mTermRead,val,db]
lemma fullEval_embed(l:List MTerm):fullEval (l.map fullTermEmbed)=mEval l:=by
 simp [fullEval,mEval,eval,List.map_map,Function.comp_def,fullVal_embed,mValue]
lemma fullEval_cons(t:FullTerm)(l:List FullTerm):fullEval (t::l)=fullVal t+fullEval l:=rfl
lemma fullEval_append(l k:List FullTerm):fullEval (l++k)=fullEval l+fullEval k:=by simp [fullEval,List.sum_append]
def fullPTerm(i j:Fin 2)(t:FullTerm):List FullTerm:=
 [⟨t.z,(fullP t.p.1 i j,t.p.2)⟩,⟨t.z,(t.p.1,fullP t.p.2 i j)⟩]
def fullLTerm(a:Bool)(t:FullTerm):List FullTerm:=
 [⟨t.z*fullLCoeff t.p.1 a,(fullL t.p.1 a,t.p.2)⟩,⟨t.z*fullLCoeff t.p.2 a,(t.p.1,fullL t.p.2 a)⟩]
lemma full_PTerm_sound(i j:Fin 2)(t:FullTerm):
 doubleOp (P i j) (fullVal t)=fullEval (fullPTerm i j t):=by
 simp [fullVal,fullPTerm,fullEval,map_smul,evenTwo_read,full_P_actual,smul_add]
lemma full_LTerm_sound(a:Bool)(t:FullTerm):
 doubleOp (spinLower a) (fullVal t)=fullEval (fullLTerm a t):=by
 unfold fullVal fullLTerm
 simp only [map_smul,evenTwo_read,full_L_actual,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_add,smul_smul]
 simp [fullEval,fullVal,Int.cast_mul]
theorem full_PCompile(i j:Fin 2)(l:List FullTerm):doubleOp (P i j) (fullEval l)=fullEval (l.flatMap (fullPTerm i j)):=by
 induction l with
 | nil=>simp [fullEval]
 | cons t l ih=>rw [fullEval_cons,map_add,full_PTerm_sound,ih,List.flatMap_cons,fullEval_append]
theorem full_LCompile(a:Bool)(l:List FullTerm):doubleOp (spinLower a) (fullEval l)=fullEval (l.flatMap (fullLTerm a)):=by
 induction l with
 | nil=>simp [fullEval]
 | cons t l ih=>rw [fullEval_cons,map_add,full_LTerm_sound,ih,List.flatMap_cons,fullEval_append]

#print axioms full_PCompile
#print axioms full_LCompile
#print axioms fullEval_embed
end AdS5CFT4.SUSY.Singleton.Stress
