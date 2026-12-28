import AdS5CFT4.Protected.GiantCofactorGram
import AdS5CFT4.Protected.GiantHHLColorMinor

/-! Two distinct replacement slots of the literal maximal
determinant. This is the mixed derivative in the original N²
matrix coordinates, including coincident rows/columns. The
surviving full permutation terms have two absent rows/columns. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial Matrix
open scoped Classical ComplexConjugate
variable {N:ℕ}

def doubleCofactor(a b c d:I N):P N:=pderiv (c,d) (pderiv (a,b) (Exterior.entries N).det)
def fiber2(a b c d:I N):Finset (Perm N):=univ.filter (fun p=>p b=a∧p d=c)
def remains(b d:I N):Finset (I N):=(univ.erase b).erase d
def graph2(b d:I N)(p:Perm N):Finset (Exterior.Edge N):=(remains b d).image (fun i=>(p i,i))
def word(p:Perm N)(S:Finset (I N)):P N:=∏i∈S,X (p i,i)

lemma actual_word_deriv(p:Perm N)(S:Finset (I N))(a b:I N):
 pderiv (a,b) (word p S)=if b∈S∧p b=a then word p (S.erase b) else 0:=by
 have out(T:Finset (I N))(h:b∉T):pderiv (a,b) (word p T)=0:=by
  unfold word
  apply GiantHHL.Color.pderiv_prod_zero
  intro i hi
  have e:i≠b:=by intro E;subst i;exact h hi
  simp [pderiv_X,Pi.single_apply,Prod.ext_iff,Ne.symm e]
 by_cases H:b∈S
 · have G:b∉S.erase b:=by simp
   have F:word p S=X (p b,b)*word p (S.erase b):=(mul_prod_erase _ _ H).symm
   rw [F,pderiv_mul,out _ G,mul_zero,add_zero]
   simp [H,pderiv_X,Pi.single_apply,Prod.ext_iff,eq_comm,ite_mul]
 · simp [out _ H,H]

lemma actual_two_deriv(p:Perm N)(a b c d:I N):
 pderiv (c,d) (pderiv (a,b) (word p univ))=
 if d≠b∧p b=a∧p d=c then word p (remains b d) else 0:=by
 rw [actual_word_deriv]
 simp only [mem_univ,true_and]
 by_cases H:p b=a
 · rw [if_pos H,actual_word_deriv]
   simp [H,remains,mem_erase]
 · simp [H]

lemma graph2_word(p:Perm N)(b d:I N):
 word p (remains b d)=monomial (Exterior.occ (graph2 b d p)) 1:=by
 have E:(∏e∈graph2 b d p,(X e:P N))=word p (remains b d):=by
  unfold graph2 word
  apply prod_image
  intro i _ j _ H
  exact congrArg Prod.snd H
 rw [←E]
 simpa [Exterior.occ] using MvPolynomial.prod_X_pow (R:=ℂ) (fun _ :Exterior.Edge N=>1) (graph2 b d p)

theorem actual_double_expansion(a b c d:I N)(h:b≠d):
 doubleCofactor a b c d=∑p∈fiber2 a b c d,monomial (Exterior.occ (graph2 b d p)) (sign p):=by
 unfold doubleCofactor
 rw [Matrix.det_apply']
 change pderiv (c,d) (pderiv (a,b) (∑p:Perm N,((p.sign:ℤ):P N)*word p univ))=_
 simp only [map_sum,pderiv_mul,Derivation.map_intCast,zero_mul,zero_add,actual_two_deriv]
 unfold fiber2
 rw [sum_filter]
 apply sum_congr rfl
 intro p _
 by_cases H:p b=a∧p d=c
 · rw [if_pos ⟨h.symm,H⟩,if_pos H,graph2_word]
   have E:((p.sign:ℤ):P N)=C (sign p):=by simp [sign]
   rw [E,C_mul_monomial,mul_one]
 · simp [H,h.symm]

lemma repeated_column(a b c:I N):doubleCofactor a b c b=0:=by
 unfold doubleCofactor
 rw [Matrix.det_apply']
 change pderiv (c,b) (pderiv (a,b) (∑p:Perm N,((p.sign:ℤ):P N)*word p univ))=_
 simp [map_sum,pderiv_mul,Derivation.map_intCast,actual_two_deriv]

lemma repeated_row(a b d:I N):doubleCofactor a b a d=0:=by
 by_cases h:b=d
 · subst d;exact repeated_column a b a
 rw [actual_double_expansion _ _ _ _ h]
 apply sum_eq_zero
 intro p hp
 have H:p b=a∧p d=a:=by simpa [fiber2] using hp
 exact (h (p.injective (H.1.trans H.2.symm))).elim

lemma graph2_column(b d:I N)(p:Perm N):(graph2 b d p).image Prod.snd=remains b d:=by
 ext j;simp [graph2,Finset.image_image]
lemma graph2_row(a b c d:I N)(p:Perm N)(hb:p b=a)(hd:p d=c):
 (graph2 b d p).image Prod.fst=remains a c:=by
 ext i
 simp only [graph2,Finset.image_image,Function.comp_def,Finset.mem_image,remains,mem_erase,mem_univ,and_true]
 constructor
 · rintro ⟨j,⟨jd,jb⟩,rfl⟩
   exact ⟨fun H=>jd (p.injective (H.trans hd.symm)),fun H=>jb (p.injective (H.trans hb.symm))⟩
 · rintro ⟨ic,ia⟩
   refine ⟨p.symm i,⟨?_,?_⟩,p.apply_symm_apply i⟩
   · intro H;apply ic;rw [←p.apply_symm_apply i,H,hd]
   · intro H;apply ia;rw [←p.apply_symm_apply i,H,hb]

lemma graph2_same_fiber(a b c d:I N)(p q:Perm N)(hp:p b=a∧p d=c)(hq:q b=a∧q d=c)
 (E:graph2 b d p=graph2 b d q):p=q:=by
 apply Equiv.ext
 intro i
 by_cases B:i=b
 · subst i;exact hp.1.trans hq.1.symm
 by_cases D:i=d
 · subst i;exact hp.2.trans hq.2.symm
 have H:(p i,i)∈graph2 b d p:=mem_image.mpr ⟨i,by simp [remains,B,D],rfl⟩
 rw [E] at H
 obtain ⟨j,_,J⟩:=mem_image.mp H
 have K:j=i:=congrArg Prod.snd J
 subst j
 exact (congrArg Prod.fst J).symm

#print axioms actual_double_expansion
#print axioms graph2_same_fiber
end AdS5CFT4.Protected.GiantCofactor
