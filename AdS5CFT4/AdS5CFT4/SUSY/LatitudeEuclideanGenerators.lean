import AdS5CFT4.SUSY.LatitudeEuclideanKappa
/-! Actual continued RR Killing generators on the standard
Euclidean complex doublet in the σ₂ eigenbasis. The Euclidean
Γ₀=i GA₀ makes Γ_*=-iΓEucl01234 σ₂=va σ₂ in (A.2) of
Faraggi–Moreno arXiv:2405.20391. The two chosen transport
generators are consequently −i va P (hyperbolic) and −i va A
(circular). Derive the precise Clifford signs in the same
actual 32×32 representation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def EuclVA:M32:=(Complex.I • GA 0)*GA 1*GA 2*GA 3*GA 4
lemma EuclVA_continued:(-Complex.I) • EuclVA=va:=by
 unfold EuclVA va
 simp only [smul_mul_assoc,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
lemma va_sq:va*va= -(1:M32):=by
 rw [aVolume]
 simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,
  Complex.I_mul_I,Matrix.fromBlocks_one,Matrix.fromBlocks_neg]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>simp [Matrix.one_apply]
lemma va_comm_A(i:Fin 5):va*GA i=GA i*va:=by
 rw [aVolume,GA,oddA]
 simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm]
lemma va_anti_S(i:Fin 5):va*GS i= -(GS i*va):=by
 rw [aVolume,GS,oddS]
 simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,
  Complex.I_mul_I,neg_mul,mul_neg,neg_neg,Matrix.fromBlocks_neg]

def KR:M32:=(-Complex.I) • (va*P)
def KS:M32:=(-Complex.I) • (va*A)
lemma KR_sq:KR*KR=1:=by
 unfold KR
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,
  show (va*P)*(va*P)=va*(P*va)*P by noncomm_ring,
  show P*va=va*P from (va_comm_A 1).symm,
  show va*(va*P)*P=(va*va)*(P*P) by noncomm_ring,va_sq,lg_sq 0,mul_one,
  show -Complex.I * -Complex.I=(-1:ℂ) by rw [neg_mul,mul_neg,neg_neg,Complex.I_mul_I],
  neg_one_smul,neg_neg]
lemma KS_sq:KS*KS= -(1:M32):=by
 have E:(va*A)*(va*A)=1:=by
  calc
   _=va*(A*va)*A:=by noncomm_ring
   _= -((va*va)*(A*A)):=by
     rw [show A*va= -(va*A) by rw [show va*A= -(A*va) from va_anti_S 0,neg_neg]]
     noncomm_ring
   _=_:=by rw [va_sq,lg_sq 2,mul_one,neg_neg]
 unfold KS
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,E,
   show -Complex.I * -Complex.I=(-1:ℂ) by rw [neg_mul,mul_neg,neg_neg,Complex.I_mul_I],neg_one_smul]
lemma KR_KS:KR*KS=KS*KR:=by
 unfold KR KS
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,
     smul_mul_assoc,mul_smul_comm,smul_smul]
 apply congrArg (fun X:M32=>((-Complex.I)*(-Complex.I)) • X)
 calc
  _=va*(P*va)*A:=by noncomm_ring
  _=va*va*P*A:=by rw [show P*va=va*P from (va_comm_A 1).symm];noncomm_ring
  _= -(va*va)*(A*P):=by rw [mul_assoc (va*va) P A,lg_anti 0 2 (by decide),mul_neg,neg_mul]
  _=va*(A*va)*P:=by
    rw [show A*va= -(va*A) by rw [show va*A= -(A*va) from va_anti_S 0,neg_neg]]
    noncomm_ring
  _=_:=by noncomm_ring
lemma KR_P:KR*P=P*KR:=by
 unfold KR
 rw [smul_mul_assoc,mul_smul_comm,show P*(va*P)=(P*va)*P by noncomm_ring,
   show P*va=va*P from (va_comm_A 1).symm]
lemma KR_Q:KR*Q= -(Q*KR):=by
 unfold KR
 rw [smul_mul_assoc,mul_smul_comm,show (va*P)*Q=va*(P*Q) by noncomm_ring,
  lg_anti 0 1 (by decide),mul_neg,smul_neg,show Q*(va*P)=(Q*va)*P by noncomm_ring,
  show Q*va=va*Q from (va_comm_A 2).symm,mul_assoc]
lemma KR_A:KR*A=A*KR:=by
 unfold KR
 rw [smul_mul_assoc,mul_smul_comm]
 apply congrArg (fun X:M32=>(-Complex.I) • X)
 calc
  _=va*(P*A):=by noncomm_ring
  _= -(va*A)*P:=by rw [lg_anti 0 2 (by decide)];noncomm_ring
  _=_:=by rw [show va*A= -(A*va) from va_anti_S 0,neg_neg,mul_assoc]
lemma KR_B:KR*B=B*KR:=by
 unfold KR
 rw [smul_mul_assoc,mul_smul_comm]
 apply congrArg (fun X:M32=>(-Complex.I) • X)
 calc
  _=va*(P*B):=by noncomm_ring
  _= -(va*B)*P:=by rw [lg_anti 0 3 (by decide)];noncomm_ring
  _=_:=by rw [show va*B= -(B*va) from va_anti_S 1,neg_neg,mul_assoc]
lemma KS_P:KS*P= -(P*KS):=by
 unfold KS
 rw [smul_mul_assoc,mul_smul_comm,show (va*A)*P=va*(A*P) by noncomm_ring,
  lg_anti 2 0 (by decide),mul_neg,smul_neg,show P*(va*A)=(P*va)*A by noncomm_ring,
  show P*va=va*P from (va_comm_A 1).symm,mul_assoc]
lemma KS_Q:KS*Q= -(Q*KS):=by
 unfold KS
 rw [smul_mul_assoc,mul_smul_comm,show (va*A)*Q=va*(A*Q) by noncomm_ring,
  lg_anti 2 1 (by decide),mul_neg,smul_neg,show Q*(va*A)=(Q*va)*A by noncomm_ring,
  show Q*va=va*Q from (va_comm_A 2).symm,mul_assoc]
lemma KS_A:KS*A= -(A*KS):=by
 unfold KS
 rw [smul_mul_assoc,mul_smul_comm,show A*(va*A)=(A*va)*A by noncomm_ring,
   show A*va= -(va*A) by rw [show va*A= -(A*va) from va_anti_S 0,neg_neg],
   neg_mul,smul_neg,neg_neg]
lemma KS_B:KS*B=B*KS:=by
 unfold KS
 rw [smul_mul_assoc,mul_smul_comm]
 apply congrArg (fun X:M32=>(-Complex.I) • X)
 calc
  _=va*(A*B):=by noncomm_ring
  _= -(va*B)*A:=by rw [lg_anti 2 3 (by decide)];noncomm_ring
  _=_:=by rw [show va*B= -(B*va) from va_anti_S 1,neg_neg,mul_assoc]
#print axioms EuclVA_continued
#print axioms KR_sq
#print axioms KS_sq
#print axioms KR_KS
end AdS5CFT4.SUSY.IIBSpin.Latitude
