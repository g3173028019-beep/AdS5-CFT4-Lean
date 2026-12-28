import AdS5CFT4.Moduli.CoulombRegulatedSpinTrace
import AdS5CFT4.SUSY.ClassicalSYMChargeConjugation
/-! The actual charge intertwiner multiplied by an unused Wick gamma
is even. On the true Weyl block it is invertible and intertwines the
transpose of every bivector not involving that unused axis. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.ClassicalSYM
namespace AdS5CFT4.Moduli.RegulatedW
def Even(A:M32):Prop:=∃ B C:M16,A=fromBlocks B 0 0 C
lemma even_pair(i j:I10):Even (fullPair i j):=fullPair_blocks i j
lemma even_lorentz_pair(i j:I10):Even (gPair i j):=by
 unfold Even
 rcases i with i|i <;>rcases j with j|j <;>
 simp only [gPair,g10,Sum.elim_inl,Sum.elim_inr,GA,GS,oddA,oddS,Matrix.fromBlocks_multiply,
   zero_mul,mul_zero,zero_add,add_zero] <;>exact ⟨_,_,rfl⟩
lemma even_mul {A B:M32}(ha:Even A)(hb:Even B):Even (A*B):=by
 obtain ⟨X,Y,rfl⟩:=ha
 obtain ⟨U,V,rfl⟩:=hb
 exact ⟨X*U,Y*V,by simp [Matrix.fromBlocks_multiply]⟩
lemma even_smul(c:ℂ){A:M32}(ha:Even A):Even (c • A):=by
 obtain ⟨X,Y,rfl⟩:=ha
 exact ⟨c • X,c • Y,by simp [Matrix.fromBlocks_smul]⟩
lemma even_sub{A B:M32}(ha:Even A)(hb:Even B):Even (A-B):=by
 obtain ⟨X,Y,rfl⟩:=ha
 obtain ⟨U,V,rfl⟩:=hb
 refine ⟨X-U,Y-V,?_⟩
 ext a b;rcases a with a|a <;>rcases b with b|b <;>simp
lemma top_mul_of_left{A:M32}(ha:Even A)(B:M32):
 (A*B).toBlocks₁₁=A.toBlocks₁₁*B.toBlocks₁₁:=by
 obtain ⟨X,Y,rfl⟩:=ha
 rw [←Matrix.fromBlocks_toBlocks B]
 simp [Matrix.fromBlocks_multiply]
lemma top_mul_of_right(A:M32){B:M32}(hb:Even B):
 (A*B).toBlocks₁₁=A.toBlocks₁₁*B.toBlocks₁₁:=by
 obtain ⟨X,Y,rfl⟩:=hb
 rw [←Matrix.fromBlocks_toBlocks A]
 simp [Matrix.fromBlocks_multiply]
lemma top_one:(1:M32).toBlocks₁₁=1:=by ext a b;simp [Matrix.toBlocks₁₁,Matrix.one_apply]
lemma top_transpose(A:M32):(Aᵀ).toBlocks₁₁=(A.toBlocks₁₁)ᵀ:=rfl
lemma top_neg(A:M32):(-A).toBlocks₁₁= -A.toBlocks₁₁:=rfl
lemma top_sub(A B:M32):(A-B).toBlocks₁₁=A.toBlocks₁₁-B.toBlocks₁₁:=rfl
lemma top_smul(c:ℂ)(A:M32):(c • A).toBlocks₁₁=c • A.toBlocks₁₁:=rfl
lemma actual_h_square:realH*realH= -1:=by
 unfold realH
 rw [neg_mul_neg,g10_sq]
 norm_num [timeIdx,sig10]
def chargeInv:M32:=(-realH)*majoranaB
lemma charge_right_inv:chargeC*chargeInv=1:=by
 unfold chargeC chargeInv
 calc
  _= -(majoranaB*(realH*realH)*majoranaB):=by noncomm_ring
  _=_:=by rw [actual_h_square];simp [majoranaB_square]
lemma charge_left_inv:chargeInv*chargeC=1:=by
 unfold chargeC chargeInv
 calc
  _= -(realH*(majoranaB*majoranaB)*realH):=by noncomm_ring
  _=_:=by rw [majoranaB_square,mul_one,actual_h_square,neg_neg]
def chargeEven(b:I10):M32:=chargeC*euGamma b
def chargeEvenInv(b:I10):M32:=euGamma b*chargeInv
lemma actual_charge_even(b:I10):Even (chargeEven b):=by
 have hb:Even majoranaB:=even_mul (even_mul (even_lorentz_pair _ _) (even_lorentz_pair _ _))
    (even_lorentz_pair _ _)
 have he:chargeEven b=(-wick b) • (majoranaB*gPair timeIdx b):=by
  unfold chargeEven chargeC realH euGamma gPair
  rw [mul_smul_comm, mul_neg,neg_mul]
  simp only [neg_smul,smul_neg,mul_assoc]
 rw [he]
 exact even_smul _ (even_mul hb (even_lorentz_pair _ _))
lemma chargeEven_right(b:I10):chargeEven b*chargeEvenInv b=1:=by
 unfold chargeEven chargeEvenInv
 rw [←mul_assoc,mul_assoc chargeC,eu_sq,mul_one,charge_right_inv]
lemma chargeEven_left(b:I10):chargeEvenInv b*chargeEven b=1:=by
 unfold chargeEvenInv chargeEven
 rw [mul_assoc,←mul_assoc chargeInv,charge_left_inv,one_mul,eu_sq]
lemma charge_even_intertwine(b i j:I10)(ij:i≠j)(bi:b≠i)(bj:b≠j):
 (fullPair i j)ᵀ*chargeEven b= -(chargeEven b*fullPair i j):=by
 have g(s:I10):(euGamma s)ᵀ*chargeC= -(chargeC*euGamma s):=by
  rw [euGamma,Matrix.transpose_smul,smul_mul_assoc,charge_intertwine,mul_smul_comm,smul_neg]
 have A:(fullPair i j)ᵀ*chargeC=chargeC*fullPair j i:=by
  unfold fullPair
  rw [Matrix.transpose_mul,mul_assoc,g i, mul_neg,←mul_assoc,g j,neg_mul,neg_neg,mul_assoc]
 have P:fullPair j i= -(fullPair i j):=eu_anti ij.symm
 unfold chargeEven
 rw [←mul_assoc,A,P,mul_neg,neg_mul,mul_assoc,full_move ij b]
 simp [legSign,bi,bj,←mul_assoc]
lemma top_charge_even_right(b:I10):
 (chargeEven b).toBlocks₁₁*(chargeEvenInv b).toBlocks₁₁=1:=by
 rw [←top_mul_of_left (actual_charge_even b),chargeEven_right,top_one]
lemma top_charge_even_left(b:I10):
 (chargeEvenInv b).toBlocks₁₁*(chargeEven b).toBlocks₁₁=1:=by
 rw [←top_mul_of_right _ (actual_charge_even b),chargeEven_left,top_one]
theorem chiral_charge_intertwine(b i j:I10)(ij:i≠j)(bi:b≠i)(bj:b≠j):
 (plusPair i j)ᵀ*(chargeEven b).toBlocks₁₁= -((chargeEven b).toBlocks₁₁*plusPair i j):=by
 have H:=congrArg Matrix.toBlocks₁₁ (charge_even_intertwine b i j ij bi bj)
 rw [top_mul_of_right _ (actual_charge_even b),top_transpose,top_neg,top_mul_of_left (actual_charge_even b)] at H
 exact H
#print axioms chiral_charge_intertwine
#print axioms top_charge_even_right
#print axioms top_charge_even_left
end AdS5CFT4.Moduli.RegulatedW
