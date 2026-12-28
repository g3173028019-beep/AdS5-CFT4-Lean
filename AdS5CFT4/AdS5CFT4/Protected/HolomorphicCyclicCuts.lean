import AdS5CFT4.Perturbative.HolomorphicFtermVertex
import AdS5CFT4.Perturbative.TraceWord
noncomputable section
namespace AdS5CFT4.Protected.HoloTrace
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly letter)
open AdS5CFT4.Perturbative (tr_list entry_list trace_sandwich sandwich_entry sum_list_swap)
open scoped Classical BigOperators
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
abbrev PM(F ι:Type*):=Matrix ι ι (Poly F ι)
abbrev Cut(F:Type*):=List F×List F
def rootCuts(f:F):List F→List (Cut F)
 | []=>[]
 | g::w=>(if g=f then [([],w)] else [])++(rootCuts f w).map (fun c=>(g::c.1,c.2))
def word:List F→PM F ι
 | []=>1
 | f::w=>letter f*word w
def obs(w:List F):Poly F ι:=(word w:PM F ι).trace
theorem word_append(a b:List F):(word (a++b):PM F ι)=word a*word b:=by
 induction a with
 | nil=>simp [word]
 | cons f a IH=>simp only [List.cons_append,word,IH,Matrix.mul_assoc]
theorem obs_rotate(a b:List F):(obs (a++b):Poly F ι)=obs (b++a):=by
 simp only [obs,word_append,Matrix.trace_mul_comm (word a) (word b)]
def part(f:F)(i j:ι)(P:Poly F ι):Poly F ι:=pderiv (f,j,i) P
def dMat(f:F)(i j:ι)(A:PM F ι):PM F ι:=fun a b=>part f i j (A a b)
lemma dMat_mul(f:F)(i j:ι)(A B:PM F ι):dMat f i j (A*B)=dMat f i j A*B+A*dMat f i j B:=by
 ext a b;simp only [dMat,part,Matrix.mul_apply,map_sum,pderiv_mul,sum_add_distrib,Matrix.add_apply]
lemma part_trace(f:F)(i j:ι)(A:PM F ι):part f i j A.trace=(dMat f i j A).trace:=by simp [part,dMat,Matrix.trace]
lemma dMat_one(f:F)(i j:ι):dMat f i j (1:PM F ι)=0:=by ext a b;by_cases h:a=b <;>simp [dMat,part,Matrix.one_apply,h]
lemma dMat_letter(f g:F)(i j:ι):dMat f i j (letter (ι:=ι) g)=if f=g then Matrix.single j i 1 else 0:=by
 ext a b
 by_cases h:f=g
 · subst g
   by_cases E:a=j∧b=i
   · rcases E with ⟨rfl,rfl⟩;simp [dMat,part,letter]
   · have Q:(f,a,b)≠(f,j,i):=by simp [Prod.mk.injEq,E]
     simp [dMat,part,letter,pderiv_X_of_ne Q,Matrix.single_apply,show ¬(j=a∧i=b) by tauto]
 · have Q:(g,a,b)≠(f,j,i):=by simp [Prod.mk.injEq,Ne.symm h]
   simp [dMat,part,letter,pderiv_X_of_ne Q,h]
theorem dMat_word(f:F)(i j:ι)(w:List F):dMat f i j (word w:PM F ι)=
 ((rootCuts f w).map fun c=>word c.1*Matrix.single j i 1*word c.2).sum:=by
 induction w with
 | nil=>simp [word,rootCuts,dMat_one]
 | cons g w IH=>
   have lift(l:List (Cut F)):
     ((l.map fun c:Cut F=>(g::c.1,c.2)).map (fun c:Cut F=>(word c.1:PM F ι)*Matrix.single j i 1*word c.2)).sum=
     letter g*(l.map fun c=>word c.1*Matrix.single j i 1*word c.2).sum:=by
    induction l with
    | nil=>simp
    | cons p l h=>simp only [List.map_cons,List.sum_cons,word,Matrix.mul_assoc,mul_add] at h ⊢;rw [h]
   simp only [rootCuts,word,dMat_mul,IH,List.map_append,List.sum_append,lift,dMat_letter]
   by_cases h:g=f
   · subst g;simp [word]
   · simp [h,Ne.symm h]
theorem part_obs(f:F)(i j:ι)(w:List F):part f i j (obs w:Poly F ι)=
 ((rootCuts f w).map fun c=>(word (c.2++c.1):PM F ι) i j).sum:=by
 simp only [obs,part_trace,dMat_word,tr_list,trace_sandwich,word_append]
theorem part_word_entry(f:F)(i j a b:ι)(w:List F):part f i j ((word w:PM F ι) a b)=
 ((rootCuts f w).map fun c=>(word c.1:PM F ι) a j*word c.2 i b).sum:=by
 change dMat f i j (word w) a b=_
 rw [dMat_word,entry_list];simp only [sandwich_entry]
lemma part_list{β:Type*}(l:List β)(A:β→Poly F ι)(f:F)(i j:ι):part f i j (l.map A).sum=(l.map fun x=>part f i j (A x)).sum:=by
 induction l with
 | nil=>simp [part]
 | cons x l IH=>simp only [List.map_cons,List.sum_cons,part,map_add] at IH ⊢;rw [IH]
def orderedCuts(f g:F)(w:List F):PM F ι:=
 ((rootCuts f w).map fun c=>((rootCuts g (c.2++c.1)).map fun d=>(obs d.1:Poly F ι)•(word d.2:PM F ι)).sum).sum
theorem orderedCuts_entries(f g:F)(w:List F)(i k:ι):
 (∑j:ι,part g i j (part f j k (obs w:Poly F ι)))=(orderedCuts f g w:PM F ι) i k:=by
 simp only [part_obs,part_list,part_word_entry,sum_list_swap,←sum_mul]
 simp only [orderedCuts,entry_list,Matrix.smul_apply,smul_eq_mul,obs,Matrix.trace,Matrix.diag_apply]
#print axioms dMat_word
#print axioms part_obs
#print axioms orderedCuts_entries
end AdS5CFT4.Protected.HoloTrace
