import AdS5CFT4.SUSY.SchurIIBMajoranaMatrix
/-! The actual Wick-rotated 10d gamma matrices of the complexified MW
multiplet. Positive chirality is the literal leading 16x16 block.
Euclidean continuation uses i times the single timelike generator. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
def wick (i:I10):ℂ:=if i=Sum.inl 0 then Complex.I else 1
def euGamma(i:I10):M32:=wick i • g10 i
lemma wick_square(i:I10):wick i*wick i*sig10 i=1:=by
 by_cases h:i=Sum.inl 0 <;>simp [wick,sig10,h,Complex.I_mul_I]
lemma eu_sq(i:I10):euGamma i*euGamma i=1:=by
 rw [euGamma,smul_mul_assoc,mul_smul_comm,smul_smul,g10_sq,smul_smul,wick_square,one_smul]
lemma eu_anti{i j:I10}(h:i≠j):euGamma i*euGamma j= -(euGamma j*euGamma i):=by
 unfold euGamma
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,g10_anti h,smul_neg,mul_comm (wick i) (wick j)]
def fullPair(i j:I10):M32:=euGamma i*euGamma j
def plusPair(i j:I10):M16:=(fullPair i j).toBlocks₁₁
lemma fullPair_blocks(i j:I10):∃ A B:M16, fullPair i j=fromBlocks A 0 0 B:=by
 rcases i with i|i <;> rcases j with j|j <;>
 simp only [fullPair,euGamma,g10,Sum.elim_inl,Sum.elim_inr,GA,GS,oddA,oddS,
   Matrix.fromBlocks_smul,smul_zero,Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero] <;>
 exact ⟨_,_,rfl⟩
lemma fullPair_top(i j:I10):fullPair i j=
 fromBlocks (plusPair i j) 0 0 (fullPair i j).toBlocks₂₂:=by
 obtain ⟨A,B,h⟩:=fullPair_blocks i j
 simp [plusPair,h]
lemma top_mul_pair(i j k l:I10):(fullPair i j*fullPair k l).toBlocks₁₁=
 plusPair i j*plusPair k l:=by
 obtain ⟨A,B,h⟩:=fullPair_blocks i j
 obtain ⟨C,D,g⟩:=fullPair_blocks k l
 simp [plusPair,h,g,Matrix.fromBlocks_multiply]
lemma plus_same(i:I10):plusPair i i=1:=by
 rw [plusPair,fullPair,eu_sq];ext a b;simp [Matrix.toBlocks₁₁,Matrix.one_apply]
lemma full_square{i j:I10}(h:i≠j):fullPair i j*fullPair i j= -1:=by
 unfold fullPair
 calc
  _=euGamma i*(euGamma j*euGamma i)*euGamma j:=by noncomm_ring
  _= -((euGamma i*euGamma i)*(euGamma j*euGamma j)):=by rw [eu_anti h.symm];noncomm_ring
  _=_:=by simp [eu_sq]
lemma plus_square{i j:I10}(h:i≠j):plusPair i j*plusPair i j= -1:=by
 rw [←top_mul_pair,full_square h]
 ext a b;simp [Matrix.toBlocks₁₁,Matrix.one_apply]
lemma plus_reverse{i j:I10}(h:i≠j):plusPair j i= -(plusPair i j):=by
 unfold plusPair fullPair
 rw [eu_anti h.symm];rfl
lemma full_move{i j:I10}(h:i≠j)(k:I10):
 fullPair i j*euGamma k=legSign i j k • (euGamma k*fullPair i j):=by
 unfold fullPair euGamma
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (g10 i*g10 j)*g10 k=legSign i j k • (g10 k*(g10 i*g10 j)) by exact pair_move h k]
 simp only [smul_smul];congr 1;ring
lemma full_pair_move{i j:I10}(h:i≠j)(k l:I10):
 fullPair i j*fullPair k l=(legSign i j k*legSign i j l) • (fullPair k l*fullPair i j):=by
 change fullPair i j*(euGamma k*euGamma l)=_
 rw [←mul_assoc,full_move h k,smul_mul_assoc,mul_assoc,full_move h l,mul_smul_comm,
     smul_smul,←mul_assoc]
 rfl
lemma plus_pair_move{i j:I10}(h:i≠j)(k l:I10):
 plusPair i j*plusPair k l=(legSign i j k*legSign i j l) • (plusPair k l*plusPair i j):=by
 rw [←top_mul_pair,full_pair_move h k l]
 change (legSign i j k*legSign i j l) • (fullPair k l*fullPair i j).toBlocks₁₁=_
 rw [top_mul_pair]
#print axioms plus_square
#print axioms plus_pair_move
end AdS5CFT4.Moduli.RegulatedW
