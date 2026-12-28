import AdS5CFT4.SUSY.SchurIIBMajoranaSpinor

/-! Genuine flat Lorentzian 10d MW charge bilinear, to be used in
dimensional reduction to 4d N=4 SYM. We use the previously checked
32x32 Clifford and its actual Majorana real structure, now as
flat-space tangent matrices (no IIB background/RR dynamics).
The real-adjoint phase uses H=-Γ^0; charge matrix B^T H is skew
and intertwines Γ transpose with minus Γ. These signs are derived
from actual matrices, not assumed Fierz identities. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin SchurKK

lemma Γ_transpose(i:Fin 5):(Γ i)ᵀ=sign4 i • Γ i:=by
 fin_cases i <;> ext p q <;> rcases p with p|p <;> rcases q with q|q <;>
 fin_cases p <;> fin_cases q <;>
 norm_num [sign4,Γ,radial,off,fourth,sig,pauli,Matrix.transpose_apply,Matrix.one_apply]

lemma gaT(i:Fin 5):(ga i)ᵀ=sign4 i • ga i:=by
 rw [ga,Matrix.transpose_smul,Γ_transpose,smul_smul,smul_smul,mul_comm]

lemma tauTcast(i:Fin 4):(τ i.castSucc)ᵀ=(-sign4 i.succ) • τ i.castSucc:=by
 rw [τ_cast,Matrix.transpose_smul,Matrix.transpose_mul,Γ_transpose,Γ_transpose]
 have E:Γ i.succ*Γ 0= -(Γ 0*Γ i.succ):=by
  have H:=gamma_cliff i.succ 0
  rw [if_neg (Fin.succ_ne_zero i)] at H
  exact eq_neg_of_add_eq_zero_left H
 rw [show sign4 0=1 by norm_num [sign4],one_smul,smul_mul_assoc,E]
 module

lemma tauT(i:Fin 5):(τ i)ᵀ=signTau i • τ i:=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [τ_last,Matrix.transpose_neg,Γ_transpose,signTau]
   norm_num [sign4]
 · rw [tauTcast]
   congr 1
   fin_cases j <;>norm_num [sign4,signTau]

lemma aKT(A:M):(aK A)ᵀ=aK Aᵀ:=by
 ext ⟨i,j⟩ ⟨k,l⟩
 simp [aK,Matrix.transpose_apply,Matrix.kronecker_apply,Matrix.one_apply,eq_comm]
lemma sKT(A:M):(sK A)ᵀ=sK Aᵀ:=by
 ext ⟨i,j⟩ ⟨k,l⟩
 simp [sK,Matrix.transpose_apply,Matrix.kronecker_apply,Matrix.one_apply,eq_comm]
lemma oddAT(A:M):(oddA A)ᵀ=oddA Aᵀ:=by
 simp [oddA,Matrix.fromBlocks_transpose,aKT]
lemma oddST(A:M):(oddS A)ᵀ= -(oddS Aᵀ):=by
 simp [oddS,Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg,sKT,smul_neg,neg_smul]

theorem gamma_transpose(i:I10):(g10 i)ᵀ=(sig10 i*im10 i) • g10 i:=by
 rcases i with i|i
 · change (GA i)ᵀ=(sig10 (Sum.inl i)*im10 (Sum.inl i)) • GA i
   rw [GA,oddAT,gaT,oddA_smul]
   congr 1
   fin_cases i <;>norm_num [sig10,im10,sign4,signA]
 · change (GS i)ᵀ=(sig10 (Sum.inr i)*im10 (Sum.inr i)) • GS i
   rw [GS,oddST,tauT,oddS_smul,←neg_smul]
   congr 1
   fin_cases i <;>norm_num [sig10,im10,signTau,signS]

lemma B1T:B1ᵀ=B1:=by
 unfold B1 gPair
 rw [Matrix.transpose_mul,gamma_transpose,gamma_transpose]
 norm_num [sig10,im10,signA,smul_mul_assoc,mul_smul_comm,smul_smul,g10_anti (show (Sum.inl 2:I10)≠Sum.inl 0 by decide)]
lemma B2T:B2ᵀ= -B2:=by
 unfold B2 gPair
 rw [Matrix.transpose_mul,gamma_transpose,gamma_transpose]
 norm_num [sig10,im10,signA,signS,smul_mul_assoc,mul_smul_comm,smul_smul,
   g10_anti (show (Sum.inr 1:I10)≠Sum.inl 4 by decide)]
lemma B3T:B3ᵀ= -B3:=by
 unfold B3 gPair
 rw [Matrix.transpose_mul,gamma_transpose,gamma_transpose]
 norm_num [sig10,im10,signS,smul_mul_assoc,mul_smul_comm,smul_smul,
   g10_anti (show (Sum.inr 4:I10)≠Sum.inr 3 by decide)]
theorem majoranaT:majoranaBᵀ=majoranaB:=by
 unfold majoranaB
 rw [Matrix.transpose_mul,Matrix.transpose_mul,B1T,B2T,B3T]
 simp only [neg_mul,mul_neg,neg_neg]
 calc
   _=B3*(B1*B2):=by rw [B12_comm]
   _=(B3*B1)*B2:=by rw [mul_assoc]
   _=(B1*B3)*B2:=by rw [B13_comm]
   _=B1*(B3*B2):=by rw [mul_assoc]
   _=_:=by rw [←B23_comm,←mul_assoc]

def timeIdx:I10:=Sum.inl 0
def realH:M32:= -g10 timeIdx
def chargeC:M32:=majoranaB*realH

lemma gammaB(i:I10):g10 i*majoranaB=im10 i • (majoranaB*g10 i):=by
 have E:=majorana_gamma_move i
 rw [g10_bar,mul_smul_comm] at E
 exact E.symm

lemma realHT:realHᵀ=realH:=by
 rw [realH,Matrix.transpose_neg,gamma_transpose]
 norm_num [timeIdx,sig10,im10,signA]

theorem charge_skew:chargeCᵀ= -chargeC:=by
 rw [chargeC,Matrix.transpose_mul,majoranaT,realHT]
 unfold realH
 rw [neg_mul,gammaB,show im10 timeIdx=(-1:ℂ) by norm_num [timeIdx,im10,signA],
  neg_one_smul,neg_neg,mul_neg,neg_neg]

lemma im_sq(i:I10):im10 i*im10 i=1:=by
 rcases i with i|i <;>fin_cases i <;>norm_num [im10,signA,signS]
lemma time_move(i:I10):sig10 i • (g10 i*realH)= -(realH*g10 i):=by
 unfold realH
 by_cases h:i=timeIdx
 · subst i
   norm_num [timeIdx,sig10,mul_neg,neg_mul]
 · change (if i=timeIdx then (-1:ℂ) else 1) • (g10 i * -g10 timeIdx)=_
   rw [if_neg h,one_smul,mul_neg,neg_mul,neg_neg,g10_anti h,neg_neg]

theorem charge_intertwine(i:I10):(g10 i)ᵀ*chargeC= -(chargeC*g10 i):=by
 rw [gamma_transpose,chargeC,smul_mul_assoc,←mul_assoc,gammaB,smul_mul_assoc,smul_smul]
 rw [mul_assoc (sig10 i) (im10 i) (im10 i),im_sq,mul_one,mul_assoc]
 rw [←mul_smul_comm,time_move,mul_neg,←mul_assoc]

#print axioms gamma_transpose
#print axioms charge_skew
#print axioms charge_intertwine
end AdS5CFT4.SUSY.ClassicalSYM
