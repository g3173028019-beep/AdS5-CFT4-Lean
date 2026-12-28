import AdS5CFT4.Protected.IIBFirstMassiveOddBladeGram

/-! Literal positive chiral-block inner products for the one- and
three-form Clifford representatives. Both are actual odd maps from
the positive half to the negative half. The trace projector Gram
is exactly their original 8 by 8 Euclidean Hilbert-Schmidt Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical

lemma nth_word(l:List I8):
 ninth*word l=(-1:ℂ)^l.length • (word l*ninth):=by
 induction l with
 |nil=>simp [word]
 |cons i l IH=>
   have E:ninth*gamma8 i= -(gamma8 i*ninth):=eq_neg_of_add_eq_zero_left (ninth_anticomm i)
   rw [word,←mul_assoc,E,neg_mul,mul_assoc,IH,mul_smul_comm,←smul_neg,←neg_one_smul ℂ (gamma8 i*(word l*ninth)),smul_smul]
   simp only [List.length_cons,pow_succ]
   rw [mul_assoc]

lemma odd_blade_anticomm(A:OddBlade):ninth*blade A.val+blade A.val*ninth=0:=by
 unfold blade
 rw [nth_word,Finset.length_toList]
 rcases A.property with h|h <;>rw [h] <;>norm_num

lemma same_chiral_zero(A:OddBlade)(s t:S16)(H:chiralityPositive s=chiralityPositive t):blade A.val s t=0:=by
 have E:=congrArg (fun M:M16=>M s t) (odd_blade_anticomm A)
 rw [diagonal9] at E
 simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.zero_apply] at E
 unfold sign9 at E
 rw [H] at E
 cases z:chiralityPositive t <;>simpa [z] using E

abbrev OddBlock:=Matrix (Half false) (Half true) ℂ
def oddBlock(A:OddBlade):OddBlock:=(blade A.val).submatrix Subtype.val Subtype.val

lemma projector_diagonal:halfPlus=Matrix.diagonal (fun s:S16=>if chiralityPositive s then 1 else 0):=by
 rw [halfPlus,diagonal9]
 ext s t
 by_cases h:s=t
 · subst t
   simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq,sign9]
   cases z:chiralityPositive s <;>norm_num [z]
 · simp [Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h]

def blockGram(A B:OddBlade):ℂ:=∑s:Half true,∑t:Half false,star (oddBlock A t s)*oddBlock B t s

theorem actual_block_Gram(A B:OddBlade):blockGram A B=projectedGram A B:=by
 unfold blockGram projectedGram
 rw [projector_diagonal]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
 change (∑s:(Half true),∑t:(Half false),star (blade A.val t.val s.val)*blade B.val t.val s.val)=_
 have outer:(∑s:Half true,∑t:Half false,star (blade A.val t.val s.val)*blade B.val t.val s.val)=(∑s ∈ univ.filter (fun s:S16=>chiralityPositive s=true),∑t:Half false,star (blade A.val t.val s)*blade B.val t.val s):=by
  rw [←Finset.sum_subtype_eq_sum_filter]
  rfl
 rw [outer]
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro s hs
 by_cases H:chiralityPositive s=true
 · simp only [H,if_true,one_mul]
   have inner:(∑t:Half false,star (blade A.val t.val s)*blade B.val t.val s)=(∑t ∈ univ.filter (fun t:S16=>chiralityPositive t=false),star (blade A.val t s)*blade B.val t s):=by
    rw [←Finset.sum_subtype_eq_sum_filter];rfl
   rw [inner,Finset.sum_filter]
   apply Finset.sum_congr rfl
   intro t ht
   cases z:chiralityPositive t
   · simp [z]
   · simp [z,same_chiral_zero B t s (z.trans H.symm)]
 · simp [H]

theorem measured_odd_block(A B:OddBlade):blockGram A B=if A=B then 8 else 0:=by
 rw [actual_block_Gram,measured_projected_Gram]

#print axioms measured_odd_block
end AdS5CFT4.Protected.IIBMassive
