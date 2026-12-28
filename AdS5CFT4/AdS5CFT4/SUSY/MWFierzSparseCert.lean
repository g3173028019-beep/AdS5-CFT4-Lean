import AdS5CFT4.SUSY.MWFierzTableData

/-! Only the six independent upper-triangular skew-matrix entries
are used. The 6×6 completeness coefficients have short exact
Gaussian-integer row certificates. General ordered, reversed
and repeated indices follow algebraically from antisymmetry,
avoiding the earlier Cartesian-product decision timeout. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz

lemma zmul_comm(x y:ZC):zmul x y=zmul y x:=by ext <;> simp [zmul] <;> ring
lemma zmul_neg_left(x y:ZC):zmul (-x) y= -zmul x y:=by ext <;> simp [zmul] <;>ring
lemma zmul_neg_right(x y:ZC):zmul x (-y)= -zmul x y:=by rw [zmul_comm,zmul_neg_left,zmul_comm]
lemma certJA(a b:Fin 4):tabJA a b= -tabJA b a:=by fin_cases a <;> revert b <;> decide
lemma certJS(a b:Fin 4):tabJS a b= -tabJS b a:=by fin_cases a <;> revert b <;> decide
lemma skewA(i:Fin 5)(a b:Fin 4):tabA i a b= -tabA i b a:=by
 fin_cases i <;> fin_cases a <;> revert b <;> decide
lemma skewS(i:Fin 5)(a b:Fin 4):tabS i a b= -tabS i b a:=by
 fin_cases i <;> fin_cases a <;> revert b <;> decide

def rhs(J:Matrix (Fin 4) (Fin 4) ZC)(a b c d:Fin 4):ZC:=
 let K:=zmul (J a c) (J b d)-zmul (J a d) (J b c)
 K+K-zmul (J a b) (J c d)
def sumA(a b c d:Fin 4):ZC:=
 ∑i:Fin 5,if i=0 then -(zmul (tabA i a b) (tabA i c d)) else zmul (tabA i a b) (tabA i c d)
def sumS(a b c d:Fin 4):ZC:=∑i:Fin 5,zmul (tabS i a b) (tabS i c d)
def rowA(a b c d:Fin 4):ZC:=
 -zmul (tabA 0 a b) (tabA 0 c d)+zmul (tabA 1 a b) (tabA 1 c d)+
 zmul (tabA 2 a b) (tabA 2 c d)+zmul (tabA 3 a b) (tabA 3 c d)+zmul (tabA 4 a b) (tabA 4 c d)
def rowS(a b c d:Fin 4):ZC:=
 zmul (tabS 0 a b) (tabS 0 c d)+zmul (tabS 1 a b) (tabS 1 c d)+
 zmul (tabS 2 a b) (tabS 2 c d)+zmul (tabS 3 a b) (tabS 3 c d)+zmul (tabS 4 a b) (tabS 4 c d)
lemma sumA_row(a b c d:Fin 4):sumA a b c d=rowA a b c d:=by
 unfold sumA rowA
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
 change -zmul (tabA 0 a b) (tabA 0 c d)+(zmul (tabA 1 a b) (tabA 1 c d)+
   (zmul (tabA 2 a b) (tabA 2 c d)+(zmul (tabA 3 a b) (tabA 3 c d)+zmul (tabA 4 a b) (tabA 4 c d))))=_
 abel
lemma sumS_row(a b c d:Fin 4):sumS a b c d=rowS a b c d:=by
 unfold sumS rowS
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
 change zmul (tabS 0 a b) (tabS 0 c d)+(zmul (tabS 1 a b) (tabS 1 c d)+
  (zmul (tabS 2 a b) (tabS 2 c d)+(zmul (tabS 3 a b) (tabS 3 c d)+zmul (tabS 4 a b) (tabS 4 c d))))=_
 abel

def lo:Fin 6→Fin 4:=![0,0,0,1,1,2]
def hi:Fin 6→Fin 4:=![1,2,3,2,3,3]
lemma cover(a b:Fin 4)(h:a<b):∃i:Fin 6,lo i=a∧hi i=b:=by
 fin_cases a <;> fin_cases b <;> norm_num [Fin.lt_def] at h <;> decide
lemma certA_upper(i:Fin 6):∀j:Fin 6,rowA (lo i) (hi i) (lo j) (hi j)=rhs tabJA (lo i) (hi i) (lo j) (hi j):=by
 fin_cases i <;> decide
lemma certS_upper(i:Fin 6):∀j:Fin 6,rowS (lo i) (hi i) (lo j) (hi j)=rhs tabJS (lo i) (hi i) (lo j) (hi j):=by
 fin_cases i <;> decide

lemma rhs_left(J:Matrix (Fin 4) (Fin 4) ZC)(h:∀a b,J a b= -J b a)(a b c d:Fin 4):
 rhs J b a c d= -rhs J a b c d:=by
 unfold rhs
 simp only [zmul_comm (J b c) (J a d),zmul_comm (J b d) (J a c),h b a,zmul_neg_left]
 abel
lemma rhs_right(J:Matrix (Fin 4) (Fin 4) ZC)(h:∀a b,J a b= -J b a)(a b c d:Fin 4):
 rhs J a b d c= -rhs J a b c d:=by
 unfold rhs
 simp only [h d c,zmul_neg_right]
 abel
lemma sumA_left(a b c d:Fin 4):sumA b a c d= -sumA a b c d:=by
 unfold sumA
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 rw [skewA i b a,zmul_neg_left]
 by_cases h:i=0 <;>simp [h]
lemma sumA_right(a b c d:Fin 4):sumA a b d c= -sumA a b c d:=by
 unfold sumA
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 rw [skewA i d c,zmul_neg_right]
 by_cases h:i=0 <;>simp [h]
lemma sumS_left(a b c d:Fin 4):sumS b a c d= -sumS a b c d:=by
 unfold sumS
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro i hi
 rw [skewS i b a,zmul_neg_left]
lemma sumS_right(a b c d:Fin 4):sumS a b d c= -sumS a b c d:=by
 unfold sumS
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro i hi
 rw [skewS i d c,zmul_neg_right]
lemma zero_of_eq_neg {x:ZC}(h:x= -x):x=0:=by
 ext
 · have E:=congrArg Prod.fst h
   change x.1= -x.1 at E
   change x.1=0
   omega
 · have E:=congrArg Prod.snd h
   change x.2= -x.2 at E
   change x.2=0
   omega

theorem extend_skew(F G:Fin 4→Fin 4→Fin 4→Fin 4→ZC)
 (fl:∀a b c d,F b a c d= -F a b c d)(fr:∀a b c d,F a b d c= -F a b c d)
 (gl:∀a b c d,G b a c d= -G a b c d)(gr:∀a b c d,G a b d c= -G a b c d)
 (ordered:∀a b c d,a<b→c<d→F a b c d=G a b c d):∀a b c d,F a b c d=G a b c d:=by
 have H:∀a b,a<b→∀c d,F a b c d=G a b c d:=by
  intro a b hab c d
  rcases lt_trichotomy c d with h|h|h
  · exact ordered _ _ _ _ hab h
  · subst d
    rw [zero_of_eq_neg (fr a b c c),zero_of_eq_neg (gr a b c c)]
  · rw [fr a b d c,gr a b d c,ordered _ _ _ _ hab h]
 intro a b c d
 rcases lt_trichotomy a b with h|h|h
 · exact H _ _ h _ _
 · subst b
   rw [zero_of_eq_neg (fl a a c d),zero_of_eq_neg (gl a a c d)]
 · rw [fl b a c d,gl b a c d,H _ _ h _ _]
lemma certA(a b c d:Fin 4):sumA a b c d=rhs tabJA a b c d:=by
 apply extend_skew _ _ sumA_left sumA_right (rhs_left tabJA certJA) (rhs_right tabJA certJA)
 intro a b c d hab hcd
 obtain ⟨i,A,B⟩:=cover a b hab
 obtain ⟨j,C,D⟩:=cover c d hcd
 rw [←A,←B,←C,←D,sumA_row,certA_upper i j]
lemma certS(a b c d:Fin 4):sumS a b c d=rhs tabJS a b c d:=by
 apply extend_skew _ _ sumS_left sumS_right (rhs_left tabJS certJS) (rhs_right tabJS certJS)
 intro a b c d hab hcd
 obtain ⟨i,A,B⟩:=cover a b hab
 obtain ⟨j,C,D⟩:=cover c d hcd
 rw [←A,←B,←C,←D,sumS_row,certS_upper i j]
#print axioms certA
#print axioms certS
end AdS5CFT4.SUSY.MWFierz
