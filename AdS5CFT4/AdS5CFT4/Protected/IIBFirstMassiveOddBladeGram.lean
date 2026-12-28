import AdS5CFT4.Protected.IIBFirstMassiveCliffordWords

/-! Actual Clifford odd forms on the two transverse chiral spinor
halves. A product of one or three distinct gamma directions is
orthogonal to every different such product. The chiral trace
piece vanishes by conjugation with a direction outside their
union (≤6<8); this yields the original Hilbert-Schmidt Gram,
not a dimension-only assertion of triality. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical

abbrev OddBlade:= {s:Finset I8 // s.card=1 ∨ s.card=3}

def halfPlus:M16:=(1/2:ℂ) • (1+ninth)
def projectedGram(A B:OddBlade):ℂ:=Matrix.trace (halfPlus*((blade A.val)ᴴ*blade B.val))

lemma differs_somewhere{A B:Finset I8}(h:A≠B):∃i:I8,(i∈A∧i∉B)∨(i∈B∧i∉A):=by
 by_contra H
 apply h
 ext i
 constructor
 · intro ha;by_contra hb;exact H ⟨i,Or.inl ⟨ha,hb⟩⟩
 · intro hb;by_contra ha;exact H ⟨i,Or.inr ⟨hb,ha⟩⟩

lemma odd_card_sign(a b:OddBlade)(i:I8)(h:(i∈a.val∧i∉b.val)∨(i∈b.val∧i∉a.val)):
 (-1:ℂ)^(antiCount i a.val.toList+antiCount i b.val.toList)= -1:=by
 rw [antiCount_set,antiCount_set]
 rcases h with ⟨ha,hb⟩|⟨hb,ha⟩
 · simp only [if_pos ha,if_neg hb,Nat.sub_zero]
   rcases a.property with A|A <;>rcases b.property with B|B <;>rw [A,B] <;>norm_num
 · simp only [if_pos hb,if_neg ha,Nat.sub_zero]
   rcases a.property with A|A <;>rcases b.property with B|B <;>rw [A,B] <;>norm_num

theorem trace_distinct_blades(a b:OddBlade)(h:a≠b):Matrix.trace ((blade a.val)ᴴ*blade b.val)=0:=by
 obtain ⟨i,E⟩:=differs_somewhere (show a.val≠b.val from fun Q=>h (Subtype.ext Q))
 have H:=trace_conjugation i ((blade a.val)ᴴ*blade b.val)
 unfold blade at H
 rw [conjugate_pair,odd_card_sign a b i E,neg_one_smul,Matrix.trace_neg] at H
 unfold blade
 linear_combination -H/2

lemma missing_direction(a b:OddBlade):∃i:I8,i∉a.val∧i∉b.val:=by
 have A:a.val.card≤3:=by rcases a.property with e|e <;>omega
 have B:b.val.card≤3:=by rcases b.property with e|e <;>omega
 have H: (a.val∪b.val).card<8:=lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
 have E:∃i:I8,i∉a.val∪b.val:=by
  by_contra! H'
  have Q:a.val∪b.val=univ:=eq_univ_iff_forall.mpr H'
  rw [Q,card_univ,show Fintype.card I8=8 by decide] at H
  omega
 obtain ⟨i,h⟩:=E
 exact ⟨i,by simpa using h⟩

lemma missing_sign(a b:OddBlade)(i:I8)(ha:i∉a.val)(hb:i∉b.val):
 (-1:ℂ)^(antiCount i a.val.toList+antiCount i b.val.toList)=1:=by
 rw [antiCount_set,antiCount_set,if_neg ha,if_neg hb]
 rcases a.property with A|A <;>rcases b.property with B|B <;>rw [A,B] <;>norm_num

theorem trace_chiral_piece(a b:OddBlade):Matrix.trace (ninth*((blade a.val)ᴴ*blade b.val))=0:=by
 obtain ⟨i,ha,hb⟩:=missing_direction a b
 have H:=trace_conjugation i (ninth*((blade a.val)ᴴ*blade b.val))
 rw [conj_multiplicative,conjugation_by_ninth_anticomm] at H
 unfold blade at H
 rw [conjugate_pair,missing_sign a b i ha hb,one_smul,neg_mul,Matrix.trace_neg] at H
 unfold blade
 linear_combination -H/2

theorem measured_projected_Gram(a b:OddBlade):projectedGram a b=if a=b then 8 else 0:=by
 unfold projectedGram halfPlus
 rw [smul_mul_assoc,Matrix.trace_smul,add_mul,Matrix.trace_add,one_mul,trace_chiral_piece,add_zero]
 by_cases E:a=b
 · subst b
   rw [if_pos rfl]
   unfold blade
   rw [unit_word,Matrix.trace_one,show Fintype.card S16=16 by decide]
   norm_num
 · rw [if_neg E,trace_distinct_blades a b E,smul_zero]

theorem actual_odd_blade_count:Fintype.card OddBlade=64:=by decide

#print axioms measured_projected_Gram
#print axioms actual_odd_blade_count
end AdS5CFT4.Protected.IIBMassive
