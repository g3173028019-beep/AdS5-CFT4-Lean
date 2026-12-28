import AdS5CFT4.SUSY.BMNCohomologyWordRead
/-! Evaluate the 23-term sparse certificate on the actual O₀′
operator, not on a fitted index or an independently assumed vector.
The concrete word expansion is derived from its true color products. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
abbrev Triple:=I×I×I
def perms:List Triple:=[(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
def epsT(p:Triple):ℤ:=eps p.1 p.2.1 p.2.2
def Tword(m n:I)(p:Triple):E:=(epsT p:R) •
  (psi m p.1*psi n p.2.1*psi n p.2.2)
lemma T_words(m n:I):T m n=(perms.map (Tword m n)).sum:=by
 norm_num [T,perms,Tword,epsT,eps,Fin.sum_univ_three] <;>abel
def OwordPair(n i j:I)(p:Triple):List WTerm:=
 [⟨epsT p,[idx (n,i),idx (n,j)],
    [idx (n,i),idx (n+2,j),idx (n+1,p.1),idx (n,p.2.1),idx (n,p.2.2)]⟩,
  ⟨-epsT p,[idx (n+1,i),idx (n,j)],
    [idx (n+1,i),idx (n+2,j),idx (n+1,p.1),idx (n,p.2.1),idx (n,p.2.2)]⟩]
def Owords(n:I):List WTerm:=
 colors.flatMap (fun i=>colors.flatMap (fun j=>perms.flatMap (OwordPair n i j)))
def Oterms:List WTerm:=colors.flatMap Owords
lemma sum_flatMap_word{X Y:Type*}(l:List X)(f:X→List Y)(g:Y→E):
 ((l.flatMap f).map g).sum=(l.map (fun x=>((f x).map g).sum)).sum:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
lemma mul_listWord{X:Type*}(l:List X)(g:X→E)(z:E):
 z*(l.map g).sum=(l.map (fun x=>z*g x)).sum:=by
 induction l <;>simp [*,mul_add]
lemma pair_word_sound(n i j:I)(p:Triple):
 ((OwordPair n i j p).map wordRep).sum=
 ((phi n i*phi n j) • (psi n i*psi (n+2) j)-
   (phi (n+1) i*phi n j) • (psi (n+1) i*psi (n+2) j))*Tword (n+1) n p:=by
 rw [sub_mul]
 simp only [OwordPair,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,wordRep,
  phiWord,psiWord,psiSlot,lab_idx,phi_idx,mul_one,smul_smul,Int.cast_neg,
  neg_smul,Tword,mul_smul_comm,smul_mul_assoc,sub_mul,smul_sub,mul_assoc,sub_eq_add_neg]
 module
lemma OwordPair_sum(n i j:I):
 ((perms.flatMap (OwordPair n i j)).map wordRep).sum=
 ((phi n i*phi n j) • (psi n i*psi (n+2) j)-
   (phi (n+1) i*phi n j) • (psi (n+1) i*psi (n+2) j))*T (n+1) n:=by
 rw [sum_flatMap_word,T_words,mul_listWord]
 congr 1
 apply List.map_congr_left
 intro p hp
 exact pair_word_sound n i j p
lemma innerWords_sound(n i:I):
 ((colors.flatMap (fun j=>perms.flatMap (OwordPair n i j))).map wordRep).sum=
 ∑j:I,((phi n i*phi n j) • (psi n i*psi (n+2) j)-
   (phi (n+1) i*phi n j) • (psi (n+1) i*psi (n+2) j))*T (n+1) n:=by
 rw [sum_flatMap_word]
 simp_rw [OwordPair_sum]
 rw [colors_sum]
lemma Owords_sound(n:I):((Owords n).map wordRep).sum=term n:=by
 unfold Owords
 rw [sum_flatMap_word]
 simp_rw [innerWords_sound]
 rw [colors_sum,term,D,sub_mul,sub_mul,S_mul,S_mul]
 simp only [Finset.sum_mul,Finset.sum_sub_distrib,sub_mul]
theorem Oterms_sound:(Oterms.map wordRep).sum=O0prime:=by
 unfold Oterms O0prime
 rw [sum_flatMap_word]
 simp_rw [Owords_sound,colors_sum]

def rowValue(w:WTerm):ℤ:=(Oterms.map (wordValue w)).sum
def totalValue:ℤ:=(witness.map rowValue).sum
theorem actual_row(w:WTerm):termRead w O0prime=(rowValue w:ℂ):=by
 rw [←Oterms_sound,map_list_sum,List.map_map]
 simp_rw [Function.comp_def,termRead_word]
 unfold rowValue
 have H:=map_list_sum (Int.castRingHom ℂ) (Oterms.map (wordValue w))
 simpa [List.map_map,Function.comp_def] using H.symm
theorem actual_value:evaluate witness O0prime=(totalValue:ℂ):=by
 unfold evaluate totalValue
 simp_rw [actual_row]
 have H:=map_list_sum (Int.castRingHom ℂ) (witness.map rowValue)
 simpa [List.map_map,Function.comp_def] using H.symm
def fastWordValue(w t:WTerm):ℤ:=
 if w.bos=t.bos ∨ w.bos=t.bos.reverse then w.sign*t.sign*pairing w.odd t.odd else 0
lemma pows_pair(a b c d:Slot):pows [a,b]=pows [c,d]↔(a=c∧b=d)∨(a=d∧b=c):=by
 simp only [pows,add_zero]
 rw [Finsupp.single_add_single_eq_single_add_single (by decide:(1:ℕ)≠0) (by decide:(1:ℕ)≠0)]
 simp [lab_injective.eq_iff]
lemma length2_cases(l:List Slot)(h:l.length=2):∃a b,l=[a,b]:=by
 cases l with
 | nil=>simp at h
 | cons a l=>cases l with
  | nil=>simp at h
  | cons b l=>cases l with
   | nil=>exact ⟨a,b,rfl⟩
   | cons c l=>simp at h
lemma wordValue_fast_eq(w t:WTerm)(hw:w.bos.length=2)(ht:t.bos.length=2):
 wordValue w t=fastWordValue w t:=by
 rcases w with ⟨sw,bw,ow⟩
 rcases t with ⟨st,bt,ot⟩
 obtain ⟨a,b,rfl⟩:=length2_cases bw hw
 obtain ⟨c,d,rfl⟩:=length2_cases bt ht
 simp [wordValue,fastWordValue,pows_pair]
lemma witness_two : ∀w∈witness,w.bos.length=2:=by
 have H:witness.all (fun w=>decide (w.bos.length=2))=true:=by decide
 intro w hw
 exact of_decide_eq_true (List.all_eq_true.mp H w hw)
lemma Oterms_two : ∀t∈Oterms,t.bos.length=2:=by
 intro t ht
 unfold Oterms Owords at ht
 simp only [List.mem_flatMap] at ht
 obtain ⟨n,hn,i,hi,j,hj,p,hp,ht⟩:=ht
 simp [OwordPair] at ht
 rcases ht with rfl|rfl <;>rfl
def fastRow(w:WTerm):ℤ:=
 (colors.map (fun n=>(colors.map (fun i=>(colors.map (fun j=>
  (perms.map (fun p=>((OwordPair n i j p).map (fastWordValue w)).sum)).sum)).sum)).sum)).sum
lemma sum_flatMap_int{X Y:Type*}(l:List X)(f:X→List Y)(g:Y→ℤ):
 ((l.flatMap f).map g).sum=(l.map (fun x=>((f x).map g).sum)).sum:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
lemma rowValue_fast(w:WTerm)(hw:w∈witness):rowValue w=fastRow w:=by
 unfold rowValue
 have H:Oterms.map (wordValue w)=Oterms.map (fastWordValue w):=by
  apply List.map_congr_left
  intro t ht
  exact wordValue_fast_eq w t (witness_two w hw) (Oterms_two t ht)
 rw [H]
 unfold Oterms Owords fastRow
 simp only [sum_flatMap_int]
lemma totalValue_fast:totalValue=(witness.map fastRow).sum:=by
 unfold totalValue
 apply congrArg List.sum
 apply List.map_congr_left
 intro w hw
 exact rowValue_fast w hw
lemma witnessRow00:fastRow ⟨1,[0, 0],[0, 1, 2, 4, 7]⟩=0:=by decide
lemma witnessRow01:fastRow ⟨-1,[0, 1],[0, 1, 2, 3, 7]⟩=2:=by decide
lemma witnessRow02:fastRow ⟨1,[0, 4],[1, 2, 3, 4, 6]⟩=-2:=by decide
lemma witnessRow03:fastRow ⟨1,[0, 5],[0, 1, 3, 4, 7]⟩=0:=by decide
lemma witnessRow04:fastRow ⟨1,[0, 6],[1, 2, 4, 6, 7]⟩=0:=by decide
lemma witnessRow05:fastRow ⟨1,[0, 7],[0, 2, 4, 6, 7]⟩=2:=by decide
lemma witnessRow06:fastRow ⟨-1,[0, 7],[1, 2, 3, 6, 7]⟩=0:=by decide
lemma witnessRow07:fastRow ⟨-1,[1, 1],[0, 1, 2, 3, 6]⟩=0:=by decide
lemma witnessRow08:fastRow ⟨1,[1, 3],[1, 2, 3, 4, 6]⟩=0:=by decide
lemma witnessRow09:fastRow ⟨-2,[1, 4],[0, 1, 3, 5, 6]⟩=0:=by decide
lemma witnessRow10:fastRow ⟨1,[1, 4],[0, 2, 3, 4, 6]⟩=0:=by decide
lemma witnessRow11:fastRow ⟨-2,[1, 6],[0, 1, 5, 6, 7]⟩=0:=by decide
lemma witnessRow12:fastRow ⟨1,[1, 6],[0, 2, 4, 6, 7]⟩=0:=by decide
lemma witnessRow13:fastRow ⟨-1,[1, 7],[0, 2, 3, 6, 7]⟩=0:=by decide
lemma witnessRow14:fastRow ⟨1,[1, 8],[0, 1, 3, 6, 7]⟩=0:=by decide
lemma witnessRow15:fastRow ⟨1,[2, 4],[0, 1, 3, 4, 6]⟩=0:=by decide
lemma witnessRow16:fastRow ⟨1,[2, 6],[0, 1, 4, 6, 7]⟩=0:=by decide
lemma witnessRow17:fastRow ⟨1,[3, 3],[1, 3, 4, 5, 7]⟩=0:=by decide
lemma witnessRow18:fastRow ⟨-2,[3, 4],[1, 3, 4, 5, 6]⟩=4:=by decide
lemma witnessRow19:fastRow ⟨2,[3, 6],[1, 4, 5, 6, 7]⟩=0:=by decide
lemma witnessRow20:fastRow ⟨-1,[3, 7],[1, 3, 5, 6, 7]⟩=0:=by decide
lemma witnessRow21:fastRow ⟨1,[3, 8],[1, 3, 4, 6, 7]⟩=0:=by decide
lemma witnessRow22:fastRow ⟨1,[5, 7],[0, 3, 4, 6, 7]⟩=0:=by decide
theorem computed_value:totalValue=6:=by
 rw [totalValue_fast]
 norm_num [witness,witnessRow00,witnessRow01,witnessRow02,witnessRow03,witnessRow04,witnessRow05,witnessRow06,witnessRow07,witnessRow08,witnessRow09,witnessRow10,witnessRow11,witnessRow12,witnessRow13,witnessRow14,witnessRow15,witnessRow16,witnessRow17,witnessRow18,witnessRow19,witnessRow20,witnessRow21,witnessRow22]
theorem true_threshold_value:certMark threshold=6:=by
 change evaluate witness ((Finsupp.single 0 O0prime) 0)=6
 rw [Finsupp.single_eq_same,actual_value,computed_value]
 norm_num
/-- A genuine nonexactness certificate for the selected t^24 candidate.
It annihilates the entire differential image, not merely the enumerated
fixed-charge vector space; the witness on the actual O0′ is nonzero. -/
theorem threshold_not_exact:¬∃a:A,Q a=threshold:=by
 rintro ⟨a,h⟩
 have E:=certMark_exact a
 rw [h,true_threshold_value] at E
 norm_num at E
#print axioms Oterms_sound
#print axioms actual_value
#print axioms computed_value
#print axioms threshold_not_exact
end AdS5CFT4.SUSY.BMNCohomology
