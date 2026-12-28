import AdS5CFT4.SUSY.F1OSpOdd
/-! The straight F1 preserved algebra has a symmetric twistor
bilinear K=H J_A, with H of signature (2,2), and a skew sphere
bilinear J_S with positive Hermitian form. This is the real
orthosymplectic form appropriate to OSp(4*|4), not Sp(4,R)×SO(4).
The lower odd block follows from the physical su(2,2|4) adjoint
and the independently derived Majorana reality gate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK

def K:M:=diracH*JA
lemma HsqF:diracH*diracH=1:=gamma_square _
lemma Hsym:diracHᵀ=diracH:=by simp [diracH,Γ,radial,Matrix.fromBlocks_transpose]
lemma Hbar:mbar diracH=diracH:=by rw [diracH,mbar_Γ];simp [sign4]
lemma HstarF:diracHᴴ=diracH:=by
 change (mbar diracH)ᵀ=diracH
 rw [Hbar,Hsym]
lemma Ksym:Kᵀ=K:=by
 unfold K
 rw [Matrix.transpose_mul,JA_skew,Hsym,neg_mul]
 exact JA_H_anti.symm
lemma Kbar:mbar K=K:=by rw [K,mbar_mul,Hbar,JA_real]
lemma Ksq:K*K=1:=by
 unfold K
 calc
  _=diracH*(JA*diracH)*JA:=by noncomm_ring
  _= -(diracH*diracH*(JA*JA)):=by rw [show JA*diracH= -(diracH*JA) by rw [JA_H_anti,neg_neg]];noncomm_ring
  _=_:=by rw [HsqF,JA_sq,one_mul,neg_neg]

lemma odd_bar(B:M)(h:oddCond B):mbar B= -(JA*B*JS):=by
 have E:=congrArg (fun X:M=>JA*X) h
 change JA*(JA*mbar B)=JA*(B*JS) at E
 rw [←mul_assoc,JA_sq,neg_mul,one_mul,←mul_assoc] at E
 exact neg_eq_iff_eq_neg.mp E
lemma odd_adjoint(B:M)(h:oddCond B):Bᴴ= -(JS*Bᵀ*JA):=by
 change (mbar B)ᵀ=_
 rw [odd_bar B h,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_mul,JA_skew,JS_skew]
 noncomm_ring

def low(B:M):M:=Complex.I • (Bᴴ*diracH)
theorem lower_form(B:M)(h:oddCond B):low B=Complex.I • (JS*Bᵀ*K):=by
 have E:JA*diracH= -(diracH*JA):=by rw [JA_H_anti,neg_neg]
 have T:-(JS*Bᵀ*JA)*diracH=JS*Bᵀ*(diracH*JA):=by
  rw [neg_mul,mul_assoc (JS*Bᵀ),E,mul_neg,neg_neg]
 rw [low,odd_adjoint B h,K,T]
lemma lower_reality(B:M)(h:oddCond B):JS*mbar (low B)=low B*JA:=by
 have E:JA*diracH*JA=diracH:=by
  rw [show JA*diracH= -(diracH*JA) by rw [JA_H_anti,neg_neg],neg_mul,mul_assoc,JA_sq,mul_neg,mul_one,neg_neg]
 have F:mbar Bᴴ=Bᵀ:=by ext i j;change star (star (B j i))=B j i;simp
 have T:-(JS*Bᵀ*JA)*diracH*JA= -(JS*(Bᵀ*diracH)):=by
  rw [neg_mul,neg_mul,mul_assoc (JS*Bᵀ) JA diracH,mul_assoc (JS*Bᵀ) (JA*diracH) JA,E,mul_assoc]
 rw [low,mbar_smul,show star Complex.I= -Complex.I by simp,mbar_mul,F,Hbar,
  Matrix.mul_smul,Matrix.smul_mul,odd_adjoint B h,T,smul_neg,neg_smul]

#print axioms Ksym
#print axioms Ksq
#print axioms lower_form
#print axioms lower_reality
end AdS5CFT4.SUSY.IIBSpin.F1OSp
