import AdS5CFT4.SUSY.DyonChiral

/-! Actual oriented ten-dimensional gamma words at a D5 polar
coordinate sheet: time T=Γ_0 (lower), AdS radial R=Γ_4,
polar sphere Θ=Γ_9, transverse S⁴ volume K=Γ_5Γ_6Γ_7Γ_8.
Conventions from hep-th/9907022v3 §2.2 Eqs.2.40,2.47–57.
The positive-chirality and D3/F1 signs are stated explicitly;
the spinor transport cannot be replaced by a coordinate-independent
D5 projection. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.Baryon
abbrev T:M32:=GALower 0
abbrev R:M32:=GA 4
abbrev P:M32:=GS 4
def K:M32:=(GS 0*GS 1)*(GS 2*GS 3)
def L:M32:=R*P
def J:M32:=((T*GA 1)*(GA 2*GA 3))
def TR:M32:=T*R
def A:M32:=(T*P)*K
def B:M32:=(T*R)*K
lemma T_neg:T= -(GA 0):=by simp [GALower,η]
lemma sqT:T*T= -1:=by
 rw [T_neg,neg_mul,mul_neg,neg_neg]
 exact (by simpa [g10,sig10] using g10_sq (Sum.inl (0:Fin 5)):GA 0*GA 0= -1)
lemma sqR:R*R=1:=by simpa [g10,sig10] using g10_sq (Sum.inl (4:Fin 5))
lemma sqP:P*P=1:=by simpa [g10,sig10] using g10_sq (Sum.inr (4:Fin 5))
lemma antiPR:P*R= -(R*P):=by
 simpa only [g10,Sum.elim_inl,Sum.elim_inr] using (g10_anti (by decide:Sum.inr (4:Fin 5)≠(Sum.inl 4:I10)))
lemma antiPT:P*T= -(T*P):=by
 have E:P*GA 0= -(GA 0*P):=by
  simpa only [g10,Sum.elim_inl,Sum.elim_inr] using (g10_anti (by decide:Sum.inr (4:Fin 5)≠(Sum.inl 0:I10)))
 rw [T_neg,mul_neg,neg_mul,neg_neg,E,neg_neg]
lemma antiRT:R*T= -(T*R):=by
 have E:R*GA 0= -(GA 0*R):=by
  simpa only [g10,Sum.elim_inl] using (g10_anti (by decide:(Sum.inl (4:Fin 5):I10)≠Sum.inl 0))
 rw [T_neg,mul_neg,neg_mul,neg_neg,E,neg_neg]
lemma L_sq:L*L= -1:=by
 unfold L
 rw [show R*P*(R*P)=R*(P*R)*P by noncomm_ring,antiPR,mul_neg,neg_mul,
   show R*(R*P)*P=(R*R)*(P*P) by noncomm_ring,sqR,sqP,one_mul]
lemma TR_sq:TR*TR=1:=by
 unfold TR
 rw [show T*R*(T*R)=T*(R*T)*R by noncomm_ring,antiRT,mul_neg,neg_mul,
   show T*(T*R)*R=(T*T)*(R*R) by noncomm_ring,sqT,sqR,mul_one,neg_neg]
lemma pair_comm(i j k:I10)(hij:i≠j)(hik:i≠k):
 g10 i*(g10 j*g10 k)=(g10 j*g10 k)*g10 i:=by
 rw [←mul_assoc,g10_anti hij,neg_mul,mul_assoc,g10_anti hik,mul_neg,neg_neg,←mul_assoc]
lemma four_comm(i a b c d:I10)(ha:i≠a)(hb:i≠b)(hc:i≠c)(hd:i≠d):
 g10 i*((g10 a*g10 b)*(g10 c*g10 d))=((g10 a*g10 b)*(g10 c*g10 d))*g10 i:=by
 rw [←mul_assoc,pair_comm i a b ha hb,mul_assoc,pair_comm i c d hc hd,←mul_assoc]
lemma RK:R*K=K*R:=four_comm (.inl 4) (.inr 0) (.inr 1) (.inr 2) (.inr 3) (by decide) (by decide) (by decide) (by decide)
lemma PK:P*K=K*P:=four_comm (.inr 4) (.inr 0) (.inr 1) (.inr 2) (.inr 3) (by decide) (by decide) (by decide) (by decide)
lemma TK:T*K=K*T:=by
 rw [T_neg,neg_mul,mul_neg]
 exact congrArg Neg.neg (four_comm (.inl 0) (.inr 0) (.inr 1) (.inr 2) (.inr 3) (by decide) (by decide) (by decide) (by decide))
lemma RJ:R*J=J*R:=by
 have E:=four_comm (.inl 4) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (by decide) (by decide) (by decide) (by decide)
 simp only [g10,Sum.elim_inl] at E
 unfold J
 rw [T_neg,neg_mul,neg_mul,mul_neg,E,neg_mul]
lemma PJ:P*J=J*P:=by
 have E:=four_comm (.inr 4) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (by decide) (by decide) (by decide) (by decide)
 simp only [g10,Sum.elim_inl,Sum.elim_inr] at E
 unfold J
 rw [T_neg,neg_mul,neg_mul,mul_neg,E,neg_mul]
lemma LJ:L*J=J*L:=by unfold L;rw [mul_assoc,PJ,←mul_assoc,RJ,mul_assoc]
lemma LK:L*K=K*L:=by unfold L;rw [mul_assoc,PK,←mul_assoc,RK,mul_assoc]
lemma JLK:J*(L*K)= -chirality:=by
 have E:P*K=vs:=by rw [PK];unfold K vs;noncomm_ring
 rw [←volume_chirality]
 unfold J L va
 rw [T_neg]
 calc
  _= -(GA 0*GA 1*GA 2*GA 3*GA 4*(P*K)):=by noncomm_ring
  _=_:=by rw [E]
lemma A_TR:A*TR= -(L*K):=by
 unfold A TR
 calc
  _=T*P*(K*T)*R:=by noncomm_ring
  _=T*P*T*K*R:=by rw [←TK];noncomm_ring
  _=T*P*T*R*K:=by rw [mul_assoc (T*P*T) K R,←RK,←mul_assoc]
  _=T*(P*T)*R*K:=by noncomm_ring
  _= -((T*T)*P*R*K):=by rw [antiPT];noncomm_ring
  _=P*R*K:=by rw [sqT];noncomm_ring
  _= -(L*K):=by rw [antiPR];unfold L;noncomm_ring
lemma L_A:L*A=B:=by
 unfold L A B
 calc
  _=R*(P*T)*P*K:=by noncomm_ring
  _= -(R*T*(P*P)*K):=by rw [antiPT];noncomm_ring
  _=_:=by rw [sqP,mul_one,antiRT,neg_mul,neg_neg]
lemma A_L:A*L= -B:=by
 unfold A L B
 calc
  _=T*P*(K*R)*P:=by noncomm_ring
  _=T*P*R*K*P:=by rw [←RK];noncomm_ring
  _=T*P*R*P*K:=by rw [mul_assoc (T*P*R) K P,←PK,←mul_assoc]
  _=T*(P*R)*P*K:=by noncomm_ring
  _= -(T*R*(P*P)*K):=by rw [antiPR];noncomm_ring
  _=_:=by rw [sqP,mul_one]
lemma L_real:realOperator L:=realOp_mul (realOp_GA 4) (realOp_GS 4)
lemma L_even:Dyon.evenOp L:=by
 unfold Dyon.evenOp L
 change chirality*(g10 (.inl 4)*g10 (.inr 4))=(g10 (.inl 4)*g10 (.inr 4))*chirality
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
#print axioms JLK
#print axioms A_TR
#print axioms L_A
#print axioms A_L
end AdS5CFT4.SUSY.IIBSpin.Baryon
