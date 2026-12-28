import AdS5CFT4.SUSY.BMNCohomologyCertificateF
/-! Sound coefficient evaluation of concrete signed words, used
to evaluate the actual threshold operator with the independent dual
certificate. Pure integer pairing computes actual exterior contraction,
including repeated fermionic labels and their zeroes. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
def psiSlot(j:Slot):E:=psi (lab j).1 (lab j).2
def psiWord : List Slot→E
 | []=>1
 | j::l=>psiSlot j*psiWord l
def phiWord : List Slot→R
 | []=>1
 | j::l=>Phi j*phiWord l
lemma phiWord_monomial(l:List Slot):phiWord l=MvPolynomial.monomial (pows l) 1:=by
 induction l with
 | nil=>simp [phiWord,pows]
 | cons j l ih=>simp [phiWord,pows,Phi,MvPolynomial.X,ih,MvPolynomial.monomial_mul]
lemma pick_psiSlot(j i:Slot)(e:E):
 pick (lab j) (psiSlot i*e)=(if j=i then (1:R) else 0) • e-psiSlot i*pick (lab j) e:=by
 rw [psiSlot,pick_mul]
 simpa only [Prod.mk.eta,lab_injective.eq_iff]
def termPick(j:Slot)(r:Removal):E:=if j=r.j then (r.sign:R) • psiWord r.rest else 0
lemma sum_negE {X:Type*}(g:X→E)(l:List X):(l.map (fun x=> -g x)).sum= -(l.map g).sum:=by
 induction l <;>simp [*,neg_add,add_comm]
lemma pick_word(j:Slot)(l:List Slot):
 pick (lab j) (psiWord l)=((removals l).map (termPick j)).sum:=by
 induction l with
 | nil=>simp [psiWord,removals,pick,CliffordAlgebra.contractLeft_one]
 | cons i l ih=>
  have H:((removals l).map (fun r=>termPick j ⟨-r.sign,r.j,i::r.rest⟩)).sum=
    -(psiSlot i*((removals l).map (termPick j)).sum):=by
   have M:=map_list_sum (AddMonoidHom.mulLeft (psiSlot i)) ((removals l).map (termPick j))
   rw [List.map_map] at M
   change psiSlot i*((removals l).map (termPick j)).sum=
      ((removals l).map (fun r=>psiSlot i*termPick j r)).sum at M
   rw [M,←sum_negE]
   congr 1
   apply List.map_congr_left
   intro r hr
   by_cases h:j=r.j <;>simp [termPick,h,psiWord,mul_smul_comm,neg_smul]
  rw [psiWord,pick_psiSlot,ih]
  simp only [removals,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,sub_eq_add_neg]
  rw [H]
  by_cases h:j=i <;>simp [termPick,h]
def pairing : List Slot→List Slot→ℤ
 | [],w=>if w=[] then 1 else 0
 | j::l,w=>((removals w).map (fun r=>if j=r.j then r.sign*pairing l r.rest else 0)).sum
theorem read_word(l w:List Slot):readL l (psiWord w)=(pairing l w:R):=by
 induction l generalizing w with
 | nil=>
  cases w with
  | nil=>simp [readL,psiWord,pairing]
  | cons j w=>
   change aug (psiSlot j*psiWord w)=(if j::w=[] then (1:ℤ) else 0)
   simp [psiSlot,psi,aug_ι,map_mul]
 | cons j l ih=>
  change readL l (pick (lab j) (psiWord w))=_
  rw [pick_word,pairing]
  have H:=map_list_sum (readL l) ((removals w).map (termPick j))
  rw [List.map_map] at H
  rw [H]
  have C:=map_list_sum (Int.castRingHom R)
   ((removals w).map (fun r=>if j=r.j then r.sign*pairing l r.rest else 0))
  rw [List.map_map] at C
  change ((removals w).map (fun r=>readL l (termPick j r))).sum=
   (↑(((removals w).map (fun r=>if j=r.j then r.sign*pairing l r.rest else 0)).sum):R)
  rw [show (↑(((removals w).map (fun r=>if j=r.j then r.sign*pairing l r.rest else 0)).sum):R)=
      ((removals w).map (fun r=>((if j=r.j then r.sign*pairing l r.rest else 0:ℤ):R))).sum from C]
  congr 1
  apply List.map_congr_left
  intro r hr
  by_cases h:j=r.j <;>simp [termPick,h,map_smul,ih,smul_eq_mul,Int.cast_mul]
def wordRep(w:WTerm):E:=(w.sign:R) • (phiWord w.bos • psiWord w.odd)
def wordValue(w t:WTerm):ℤ:=
 if pows w.bos=pows t.bos then w.sign*t.sign*pairing w.odd t.odd else 0
theorem termRead_word(w t:WTerm):termRead w (wordRep t)=(wordValue w t:ℂ):=by
 rw [termRead_apply,val_apply,wordRep,map_smul,map_smul,read_word,smul_eq_mul,smul_eq_mul]
 rw [coeff_int_mul,phiWord_monomial,mul_comm _ (↑(pairing w.odd t.odd):R),coeff_int_mul]
 unfold wordValue
 by_cases h:pows w.bos=pows t.bos
 · simp [h, MvPolynomial.coeff_monomial,Int.cast_mul]
   ring
 · simp [h,Ne.symm h,MvPolynomial.coeff_monomial]
#print axioms pick_word
#print axioms read_word
#print axioms termRead_word
end AdS5CFT4.SUSY.BMNCohomology
