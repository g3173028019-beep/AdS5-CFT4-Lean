import AdS5CFT4.SUSY.DGRTSeed

/-! Actual commuting joint projectors: the two cyclic DGRT gates
are products of the genuine mixed-plane involutions iΓ_i R_i.
We derive independent trace-flipping Clifford generators, which
will count the common positive Weyl seed without assuming it. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin EuInstanton

def P(i:Fin 3):M32:=Complex.I • (G i*R i)
lemma P_sq(i:Fin 3):P i*P i=1:=by
 unfold P
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -(G i*(R i*G i)*R i):=by noncomm_ring
  _=(G i*G i)*(R i*R i):=by rw [RG_anti];noncomm_ring
  _=_:=by rw [G_sq,R_sq,one_mul]

lemma P_product(i j:Fin 3):P i*P j=G i*G j*R i*R j:=by
 unfold P
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -(G i*(R i*G j)*R j):=by noncomm_ring
  _=_:=by rw [RG_anti];noncomm_ring
lemma P_comm(i j:Fin 3):P i*P j=P j*P i:=by
 by_cases h:i=j
 · rw [h]
 · rw [P_product,P_product,G_anti j i (Ne.symm h)]
   calc
    _= -(G i*G j)*(R j*R i):=by rw [R_anti j i (Ne.symm h)];noncomm_ring
    _=_:=by noncomm_ring
lemma H1_eq:H1=P 0*P 1:=(P_product 0 1).symm
lemma H2_eq:H2=P 0*P 2:=(P_product 0 2).symm
lemma H1_sq:H1*H1=1:=by
 rw [H1_eq]
 calc
  _=P 0*(P 1*P 0)*P 1:=by noncomm_ring
  _=(P 0*P 0)*(P 1*P 1):=by rw [P_comm 1 0];noncomm_ring
  _=_:=by rw [P_sq,P_sq,one_mul]
lemma H2_sq:H2*H2=1:=by
 rw [H2_eq]
 calc
  _=P 0*(P 2*P 0)*P 2:=by noncomm_ring
  _=(P 0*P 0)*(P 2*P 2):=by rw [P_comm 2 0];noncomm_ring
  _=_:=by rw [P_sq,P_sq,one_mul]
lemma H_comm:H1*H2=H2*H1:=by
 rw [H1_eq,H2_eq]
 calc
  _=P 0*(P 1*P 0)*P 2:=by noncomm_ring
  _=(P 0*P 0)*(P 1*P 2):=by rw [P_comm 1 0];noncomm_ring
  _=(P 0*P 0)*(P 2*P 1):=by rw [P_comm 1 2]
  _=P 0*(P 2*P 0)*P 1:=by rw [P_comm 2 0];noncomm_ring
  _=_:=by noncomm_ring
lemma C_sq:chirality*chirality=1:=by
 simp [chirality,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
lemma C_P(i:Fin 3):chirality*P i=P i*chirality:=by
 unfold P
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,G_chiral,neg_mul,mul_assoc,R_chiral,mul_neg,neg_neg,←mul_assoc]
lemma C_H1:chirality*H1=H1*chirality:=by rw [H1_eq,←mul_assoc,C_P,mul_assoc,C_P,←mul_assoc]
lemma C_H2:chirality*H2=H2*chirality:=by rw [H2_eq,←mul_assoc,C_P,mul_assoc,C_P,←mul_assoc]

lemma G_P_anti(i:Fin 3):G i*P i= -(P i*G i):=by
 unfold P
 rw [mul_smul_comm,smul_mul_assoc,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,G_sq,one_mul,mul_assoc,RG_anti,mul_neg,neg_neg,←mul_assoc,G_sq,one_mul]
lemma G_P_comm(i j:Fin 3)(h:i≠j):G i*P j=P j*G i:=by
 unfold P
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,G_anti i j h,neg_mul,mul_assoc,GR_anti i j,mul_neg,neg_neg,←mul_assoc]

lemma G1_H1:G 1*H1= -(H1*G 1):=by
 rw [H1_eq,←mul_assoc,G_P_comm 1 0 (by decide),mul_assoc,G_P_anti,mul_neg,←mul_assoc]
lemma G1_H2:G 1*H2=H2*G 1:=by
 rw [H2_eq,←mul_assoc,G_P_comm 1 0 (by decide),mul_assoc,G_P_comm 1 2 (by decide),←mul_assoc]
lemma G2_H2:G 2*H2= -(H2*G 2):=by
 rw [H2_eq,←mul_assoc,G_P_comm 2 0 (by decide),mul_assoc,G_P_anti,mul_neg,←mul_assoc]

/-- The unused external Euclidean gamma anticommutes with chirality
and commutes with both even gates. It is not an additional axis
on the surface. -/
def K:M32:=EΓ (.inl 0)
lemma K_sq:K*K=1:=EΓ_sq _
lemma K_G(i:Fin 3):K*G i= -(G i*K):=by
 unfold K G
 apply EΓ_anti
 intro h
 have E: (0:Fin 5)=Fin.succ (Fin.castLE (by decide:3≤4) i):=Sum.inl.inj h
 exact Fin.succ_ne_zero _ E.symm
lemma K_R(i:Fin 3):K*R i= -(R i*K):=by unfold K R; exact EΓ_anti _ _ (by simp)
lemma K_C:K*chirality= -(chirality*K):=by unfold K; rw [e_chiral (.inl 0),neg_neg]
lemma K_P(i:Fin 3):K*P i=P i*K:=by
 unfold P
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,K_G,neg_mul,mul_assoc,K_R,mul_neg,neg_neg,←mul_assoc]
lemma K_H1:K*H1=H1*K:=by rw [H1_eq,←mul_assoc,K_P,mul_assoc,K_P,←mul_assoc]
lemma K_H2:K*H2=H2*K:=by rw [H2_eq,←mul_assoc,K_P,mul_assoc,K_P,←mul_assoc]

#print axioms H_comm
#print axioms C_H1
#print axioms C_H2
#print axioms G1_H1
#print axioms G1_H2
#print axioms G2_H2
#print axioms K_C
#print axioms K_H1
#print axioms K_H2
end AdS5CFT4.SUSY.DGRT
