import AdS5CFT4.SUSY.SchurIIBMajoranaSigns
/-! Explicit real structure for the literal 10d Lorentz Clifford
representation. B is the product of its six imaginary gamma
matrices. Derive B²=1, Bbar=B, B bar(Γ) B=Γ, and compatibility
with the actual positive Weyl chirality. Not just abstract
existence of a Majorana representation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
abbrev I10:=Fin 5⊕Fin 5
def g10(i:I10):M32:=Sum.elim GA GS i
def sig10(i:I10):ℂ:=if i=Sum.inl 0 then -1 else 1
def im10(i:I10):ℂ:=Sum.elim signA signS i
theorem cliff10(i j:I10):
 g10 i*g10 j+g10 j*g10 i=if i=j then (2*sig10 i) • (1:M32) else 0:=by
 rcases i with i|i<;>rcases j with j|j
 · simp only [g10,Sum.elim_inl]
   rw [aCliff]
   by_cases H:i=j
   · subst j;by_cases E:i=0<;>simp [E,sig10]
   · simp [H,sig10]
 · simpa [g10] using crossCliff i j
 · rw [add_comm];simpa [g10] using crossCliff j i
 · simp only [g10,Sum.elim_inr]
   rw [sCliff]
   by_cases H:i=j<;>simp [H,sig10]
lemma g10_sq(i:I10):g10 i*g10 i=sig10 i • (1:M32):=by
 have H:=cliff10 i i
 rw [if_pos rfl] at H
 ext a b
 have E:=congrArg (fun X:M32=>X a b) H
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at E⊢
 linear_combination E/2
lemma g10_anti{i j:I10}(h:i≠j):g10 i*g10 j= -(g10 j*g10 i):=by
 have H:=cliff10 i j
 rw [if_neg h] at H
 exact eq_neg_of_add_eq_zero_left H
lemma g10_bar(i:I10):mbar (g10 i)=im10 i • g10 i:=by
 rcases i with i|i
 · exact actual_GA_sign i
 · exact actual_GS_sign i
def gPair(i j:I10):M32:=g10 i*g10 j
lemma gPair_sq{i j:I10}(h:i≠j):gPair i j*gPair i j= -(sig10 i*sig10 j) • (1:M32):=by
 unfold gPair
 calc
  _= -( (g10 i*g10 i)*(g10 j*g10 j)):=by
   rw [show (g10 i*g10 j)*(g10 i*g10 j)=g10 i*(g10 j*g10 i)*g10 j by noncomm_ring,
       g10_anti h.symm]
   noncomm_ring
  _=_:=by rw [g10_sq,g10_sq,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,neg_smul]
def legSign(i j k:I10):ℂ:=if k=i∨k=j then -1 else 1
lemma pair_move{i j:I10}(h:i≠j)(k:I10):
 gPair i j*g10 k=legSign i j k • (g10 k*gPair i j):=by
 by_cases A:k=i
 · subst k
   rw [legSign,if_pos (Or.inl rfl),neg_one_smul]
   unfold gPair
   rw [mul_assoc,g10_anti h.symm,mul_neg]
 · by_cases B:k=j
   · subst k
     rw [legSign,if_pos (Or.inr rfl),neg_one_smul]
     unfold gPair
     calc
      _= (-(g10 j*g10 i))*g10 j:=congrArg (fun Z:M32=>Z*g10 j) (g10_anti h)
      _=_:=by rw [neg_mul,mul_assoc]
   · rw [legSign,if_neg (not_or_intro A B),one_smul]
     unfold gPair
     calc
      _=g10 i*(g10 j*g10 k):=by rw [mul_assoc]
      _=g10 i*(-(g10 k*g10 j)):=by rw [g10_anti (Ne.symm B)]
      _= -(g10 i*g10 k)*g10 j:=by rw [mul_neg,neg_mul,mul_assoc]
      _=_:=by rw [g10_anti (Ne.symm A),neg_neg,mul_assoc]
lemma pair_disjoint{i j k l:I10}(h:i≠j)(C:k≠i)(D:k≠j)(E:l≠i)(F:l≠j):
 gPair i j*gPair k l=gPair k l*gPair i j:=by
 change gPair i j*(g10 k*g10 l)=g10 k*g10 l*gPair i j
 rw [←mul_assoc,pair_move h,legSign,if_neg (not_or_intro C D),one_smul,mul_assoc,
     pair_move h,legSign,if_neg (not_or_intro E F),one_smul,←mul_assoc]
def B1:M32:=gPair (Sum.inl 0) (Sum.inl 2)
def B2:M32:=gPair (Sum.inl 4) (Sum.inr 1)
def B3:M32:=gPair (Sum.inr 3) (Sum.inr 4)
def majoranaB:M32:=B1*B2*B3
lemma B1_sq:B1*B1=1:=by
 unfold B1
 rw [gPair_sq (by decide)]
 norm_num [sig10]
lemma B2_sq:B2*B2= -1:=by
 unfold B2
 rw [gPair_sq (by decide)]
 norm_num [sig10]
lemma B3_sq:B3*B3= -1:=by
 unfold B3
 rw [gPair_sq (by decide)]
 norm_num [sig10]
lemma B12_comm:B1*B2=B2*B1:=pair_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
lemma B13_comm:B1*B3=B3*B1:=pair_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
lemma B23_comm:B2*B3=B3*B2:=pair_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
theorem majoranaB_square:majoranaB*majoranaB=1:=by
 unfold majoranaB
 calc
  _=B1*B2*(B3*B1)*B2*B3:=by noncomm_ring
  _=B1*(B2*B1)*B3*B2*B3:=by rw [←B13_comm];noncomm_ring
  _=B1*B1*B2*(B3*B2)*B3:=by rw [←B12_comm];noncomm_ring
  _=(B1*B1)*(B2*B2)*(B3*B3):=by rw [←B23_comm];noncomm_ring
  _=_:=by simp [B1_sq,B2_sq,B3_sq]
lemma imag_pair_bar(i j:I10)(hi:im10 i= -1)(hj:im10 j= -1):
 mbar (gPair i j)=gPair i j:=by
 unfold gPair
 rw [mbar_mul,g10_bar,g10_bar,hi,hj,neg_one_smul,neg_one_smul,neg_mul,mul_neg,neg_neg]
theorem majoranaB_bar:mbar majoranaB=majoranaB:=by
 unfold majoranaB B1 B2 B3
 rw [mbar_mul,mbar_mul,imag_pair_bar _ _ (by norm_num [im10,signA]) (by norm_num [im10,signA]),
     imag_pair_bar _ _ (by norm_num [im10,signA]) (by norm_num [im10,signS]),
     imag_pair_bar _ _ (by norm_num [im10,signS]) (by norm_num [im10,signS])]
lemma triple_move(A B C X:M32)(a b c:ℂ)
 (hA:A*X=a • (X*A))(hB:B*X=b • (X*B))(hC:C*X=c • (X*C)):
 A*B*C*X=(a*b*c) • (X*A*B*C):=by
 calc
  _=A*B*(C*X):=by noncomm_ring
  _=c • (A*(B*X)*C):=by rw [hC,mul_smul_comm];apply congrArg (fun Z:M32=>c • Z);noncomm_ring
  _=(b*c) • ((A*X)*B*C):=by rw [hB,mul_smul_comm,smul_mul_assoc,smul_smul,mul_comm c b];apply congrArg (fun Z:M32=>(b*c) • Z);noncomm_ring
  _=_:=by rw [hA,smul_mul_assoc,smul_mul_assoc,smul_smul];module
lemma B_sign_product(k:I10):
 legSign (Sum.inl 0) (Sum.inl 2) k*legSign (Sum.inl 4) (Sum.inr 1) k*
 legSign (Sum.inr 3) (Sum.inr 4) k=im10 k:=by
 rcases k with k|k<;>fin_cases k<;>norm_num [legSign,im10,signA,signS]
theorem majoranaB_move(k:I10):majoranaB*g10 k=im10 k • (g10 k*majoranaB):=by
 unfold majoranaB
 rw [←B_sign_product k]
 rw [show g10 k*(B1*B2*B3)=g10 k*B1*B2*B3 by noncomm_ring]
 exact triple_move B1 B2 B3 (g10 k)
   (legSign (Sum.inl 0) (Sum.inl 2) k)
   (legSign (Sum.inl 4) (Sum.inr 1) k)
   (legSign (Sum.inr 3) (Sum.inr 4) k)
   (pair_move (by decide) k) (pair_move (by decide) k) (pair_move (by decide) k)
theorem majorana_gamma(k:I10):majoranaB*mbar (g10 k)*majoranaB=g10 k:=by
 rw [g10_bar,mul_smul_comm,smul_mul_assoc,majoranaB_move,smul_mul_assoc,smul_smul,
     mul_assoc,majoranaB_square,mul_one]
 have H:im10 k*im10 k=1:=by rcases k with k|k<;>fin_cases k<;>norm_num [im10,signA,signS]
 rw [H,one_smul]
lemma chirality_anti10(i:I10):chirality*g10 i= -(g10 i*chirality):=by
 rcases i with i|i
 · simp [g10,chirality,GA,oddA,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
 · simp [g10,chirality,GS,oddS,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_neg,neg_smul]
lemma chirality_pair(i j:I10):chirality*gPair i j=gPair i j*chirality:=by
 unfold gPair
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
theorem majorana_chiral:chirality*majoranaB=majoranaB*chirality:=by
 have H1:chirality*B1=B1*chirality:=chirality_pair _ _
 have H2:chirality*B2=B2*chirality:=chirality_pair _ _
 have H3:chirality*B3=B3*chirality:=chirality_pair _ _
 unfold majoranaB
 calc
  _=(chirality*B1)*B2*B3:=by noncomm_ring
  _=B1*(chirality*B2)*B3:=by rw [H1];noncomm_ring
  _=B1*B2*(chirality*B3):=by rw [H2];noncomm_ring
  _=_:=by rw [H3];noncomm_ring
#print axioms majoranaB_square
#print axioms majoranaB_bar
#print axioms majorana_gamma
#print axioms majorana_chiral
end AdS5CFT4.SUSY.IIBSpin
