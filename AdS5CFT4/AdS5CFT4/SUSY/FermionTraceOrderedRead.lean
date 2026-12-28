import AdS5CFT4.SUSY.FermionDilatationGauge
import Mathlib.Data.List.Nodup
/-! A computable integer readout of an actual ordered CAR word
by an ordered string of genuine color annihilators. The integer
sign is derived from the original contractions, not fitted. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

def oddWordList{N:ℕ}(l:List (Color N)):Fock N:=(l.map gen).prod

lemma oddWordList_cons{N:ℕ}(p:Color N)(l:List (Color N)):
    oddWordList (p::l)=gen p*oddWordList l:=rfl

lemma A_gen_word{N:ℕ}(p q:Color N)(w:Fock N):
    A p (gen q*w)=δ p q • w-gen q*A p w:=by
  have E:=LinearMap.congr_fun (car_move p q) w
  change _=_ at E
  exact E

lemma A_word_absent{N:ℕ}(p:Color N)(l:List (Color N))(h:p∉l):
    A p (oddWordList l)=0:=by
  induction l with
  | nil=>exact A_vac p
  | cons q t ih=>
    have Hq:p≠q:=fun eq=>h (by simp [eq])
    have Ht:p∉t:=fun H=>h (by simp [H])
    rw [oddWordList_cons,A_gen_word,ih Ht]
    simp [δ,Hq]

lemma gen_word_repeated{N:ℕ}(p:Color N)(l:List (Color N))(h:p∈l):
    gen p*oddWordList l=0:=by
  induction l with
  | nil=>simp at h
  | cons q t ih=>
    rw [oddWordList_cons,←mul_assoc]
    by_cases E:p=q
    · subst q
      rw [show gen p*gen p=0 from ExteriorAlgebra.ι_sq_zero _,zero_mul]
    · rw [actual_anticommutation,neg_mul,mul_assoc,ih (by simpa [E] using h),mul_zero,neg_zero]
lemma oddWordList_not_nodup{N:ℕ}(l:List (Color N))(h:¬l.Nodup):oddWordList l=0:=by
  induction l with
  | nil=>simp at h
  | cons q t ih=>
    rw [oddWordList_cons]
    by_cases E:q∈t
    · exact gen_word_repeated q t E
    · have H:¬t.Nodup:=fun H=>h (List.nodup_cons.mpr ⟨E,H⟩)
      rw [ih H,mul_zero]

lemma A_word_erase{N:ℕ}(p:Color N)(l:List (Color N))(h:l.Nodup)(hp:p∈l):
    A p (oddWordList l)=((-1:ℂ)^l.idxOf p) • oddWordList (l.erase p):=by
  induction l with
  | nil=>simp at hp
  | cons q t ih=>
    obtain ⟨Hnot,Ht⟩:=List.nodup_cons.mp h
    rw [oddWordList_cons,A_gen_word]
    by_cases E:q=p
    · subst q
      rw [A_word_absent p t Hnot]
      simp [δ]
    · have Hmem:p∈t:=by simpa [Ne.symm E] using hp
      rw [ih Ht Hmem,List.idxOf_cons_ne _ E,List.erase_cons_tail (not_beq_of_ne E),
        oddWordList_cons,mul_smul_comm,pow_succ]
      simp [δ,Ne.symm E,smul_smul]

def removalChain{N:ℕ}:List (Color N)→Op N
  | []=>1
  | q::qs=>removalChain qs*A q

def readSign{N:ℕ}:List (Color N)→List (Color N)→ℤ
  | [],l=>if l=[] then 1 else 0
  | q::qs,l=>if q∈l then (-1)^l.idxOf q * readSign qs (l.erase q) else 0

def actualReadSign{N:ℕ}(qs l:List (Color N)):ℤ:=if l.Nodup then readSign qs l else 0

theorem read_nodup{N:ℕ}(qs l:List (Color N))(hn:l.Nodup)(hl:qs.length=l.length):
    removalChain qs (oddWordList l)=(readSign qs l:ℂ) • (1:Fock N):=by
  induction qs generalizing l with
  | nil=>
    have H:l=[]:=List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst l;simp [removalChain,oddWordList,readSign]
  | cons q t ih=>
    simp only [removalChain,Module.End.mul_apply,readSign]
    by_cases E:q∈l
    · rw [if_pos E,A_word_erase q l hn E,map_smul,
        ih (l.erase q) (hn.sublist List.erase_sublist) (by
          have H:=List.length_erase_add_one E
          simp only [List.length_cons] at hl
          omega)]
      simp [smul_smul]
    · rw [if_neg E,A_word_absent q l E,map_zero]
      simp

theorem actual_ordered_read{N:ℕ}(qs l:List (Color N))(h:qs.length=l.length):
    removalChain qs (oddWordList l)=(actualReadSign qs l:ℂ) • (1:Fock N):=by
  unfold actualReadSign
  by_cases hn:l.Nodup
  · rw [if_pos hn,read_nodup qs l hn h]
  · rw [if_neg hn,oddWordList_not_nodup l hn,map_zero]
    simp

#print axioms actual_ordered_read
end AdS5CFT4.SUSY.FermionD2
