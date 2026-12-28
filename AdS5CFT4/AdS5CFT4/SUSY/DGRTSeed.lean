import AdS5CFT4.SUSY.DGRTVariation

/-! The three physical cyclic conditions solve for the conformal
parameter c as a function of s. The two additional conditions are
even Clifford gates on s. This proves the actual solution graph,
rather than identifying c and s as independent preserved states. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin EuInstanton

def J(j k i:Fin 3):M32:=Complex.I • (G j*G k*R i)
lemma RG_anti(i j:Fin 3):R i*G j= -(G j*R i):=by rw [GR_anti j i,neg_neg]
lemma R_bivector(i j k:Fin 3):R i*(G j*G k)=(G j*G k)*R i:=by
 calc
  _=(R i*G j)*G k:=by rw [mul_assoc]
  _= -(G j*(R i*G k)):=by rw [RG_anti];noncomm_ring
  _=_:=by rw [RG_anti];noncomm_ring
lemma bivector_sq {j k:Fin 3}(h:j≠k):(G j*G k)*(G j*G k)= -1:=by
 calc
  _=G j*(G k*G j)*G k:=by noncomm_ring
  _= -((G j*G j)*(G k*G k)):=by rw [G_anti k j h.symm];noncomm_ring
  _=_:=by rw [G_sq,G_sq,one_mul]
lemma unit_bivector {j k:Fin 3}(h:j≠k):
 (Complex.I • (G j*G k))*(Complex.I • (G j*G k))=1:=by
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,bivector_sq h,neg_one_smul,neg_neg]
lemma J_sq {j k:Fin 3}(h:j≠k)(i:Fin 3):J j k i*J j k i=1:=by
 unfold J
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 have E:(G j*G k*R i)*(G j*G k*R i)=((G j*G k)*(G j*G k))*(R i*R i):=by
  calc
   _=(G j*G k)*(R i*(G j*G k))*R i:=by noncomm_ring
   _=_:=by rw [R_bivector];noncomm_ring
 rw [E,bivector_sq h,R_sq,mul_one,neg_neg]

lemma gate_iff {j k i:Fin 3}(h:j≠k)(s c:V):
 Complex.I • ((G j*G k)*ᵥ c)+R i*ᵥ s=0 ↔ c= -(J j k i*ᵥ s):=by
 have H:∀v:V,(Complex.I • (G j*G k))*ᵥ ((Complex.I • (G j*G k))*ᵥ v)=v:=by
  intro v;rw [Matrix.mulVec_mulVec,unit_bivector h,Matrix.one_mulVec]
 have M:(Complex.I • (G j*G k))*R i=J j k i:=by rw [J,smul_mul_assoc]
 change _ ↔ _
 rw [←Matrix.smul_mulVec]
 constructor
 · intro E
   have D:=congrArg (fun v:V=>(Complex.I • (G j*G k))*ᵥ v) E
   rw [Matrix.mulVec_add,H,Matrix.mulVec_mulVec,M,Matrix.mulVec_zero] at D
   exact eq_neg_of_add_eq_zero_left D
 · intro E
   rw [E,Matrix.mulVec_neg,←M,←Matrix.mulVec_mulVec,H,neg_add_cancel]

def J0:M32:=J 2 1 0
def J1:M32:=J 0 2 1
def J2:M32:=J 1 0 2
def H1:M32:=G 0*G 1*R 0*R 1
def H2:M32:=G 0*G 2*R 0*R 2
lemma J00:J0*J0=1:=J_sq (by decide) 0
lemma J01:J0*J1=H1:=by
 unfold J0 J1 J H1
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -((G 2*G 1)*(R 0*(G 0*G 2))*R 1):=by noncomm_ring
  _= -((G 2*G 1*(G 0*G 2))*R 0*R 1):=by rw [R_bivector];noncomm_ring
  _=_:=by
   have E:G 2*G 1*(G 0*G 2)= -(G 0*G 1):=by
    calc
     _=(G 2*G 1)*(G 0*G 2):=rfl
     _= -(G 1*(G 2*G 0)*G 2):=by rw [G_anti 2 1 (by decide)];noncomm_ring
     _= G 1*G 0*(G 2*G 2):=by rw [G_anti 2 0 (by decide)];noncomm_ring
     _=_:=by rw [G_sq,mul_one,G_anti 1 0 (by decide)]
   rw [E];noncomm_ring
lemma J02:J0*J2=H2:=by
 unfold J0 J2 J H2
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -((G 2*G 1)*(R 0*(G 1*G 0))*R 2):=by noncomm_ring
  _= -((G 2*G 1*(G 1*G 0))*R 0*R 2):=by rw [R_bivector];noncomm_ring
  _=_:=by
   have E:G 2*G 1*(G 1*G 0)= -(G 0*G 2):=by
    rw [show G 2*G 1*(G 1*G 0)=G 2*(G 1*G 1)*G 0 by noncomm_ring,G_sq,mul_one,G_anti 2 0 (by decide)]
   rw [E];noncomm_ring

lemma two_gate_iff {A B H:M32}(sq:A*A=1)(prod:A*B=H)(s:V):
 A*ᵥ s=B*ᵥ s↔H*ᵥ s=s:=by
 constructor
 · intro E
   rw [←prod,←Matrix.mulVec_mulVec,←E,Matrix.mulVec_mulVec,sq,Matrix.one_mulVec]
 · intro E
   rw [←prod] at E
   have F:=congrArg (fun v:V=>A*ᵥ v) E
   rw [Matrix.mulVec_mulVec,←mul_assoc,sq,one_mul] at F
   exact F.symm

theorem seed_graph(s c:V):seed s c↔c= -(J0*ᵥ s)∧H1*ᵥ s=s∧H2*ᵥ s=s:=by
 unfold seed
 rw [gate_iff (by decide: (2:Fin 3)≠1),gate_iff (by decide:(0:Fin 3)≠2),gate_iff (by decide:(1:Fin 3)≠0)]
 change (c= -(J0*ᵥ s)∧c= -(J1*ᵥ s)∧c= -(J2*ᵥ s))↔_
 rw [←two_gate_iff J00 J01,←two_gate_iff J00 J02]
 constructor
 · rintro ⟨A,B,C⟩
   exact ⟨A,neg_injective (A.symm.trans B),neg_injective (A.symm.trans C)⟩
 · rintro ⟨A,B,C⟩
   rw [←B,←C]
   exact ⟨A,A,A⟩
lemma e_chiral(i:I10):chirality*EΓ i= -(EΓ i*chirality):=by
 unfold EΓ
 rw [mul_smul_comm,smul_mul_assoc,chirality_anti10,smul_neg]
lemma G_chiral(i:Fin 3):chirality*G i= -(G i*chirality):=e_chiral _
lemma R_chiral(i:Fin 3):chirality*R i= -(R i*chirality):=e_chiral _
lemma J_chiral(j k i:Fin 3):chirality*J j k i= -(J j k i*chirality):=by
 unfold J
 rw [mul_smul_comm,smul_mul_assoc,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 calc
  _=(chirality*G j)*G k*R i:=by noncomm_ring
  _= -(G j*(chirality*G k)*R i):=by rw [G_chiral];noncomm_ring
  _=G j*G k*(chirality*R i):=by rw [G_chiral];noncomm_ring
  _=_:=by rw [R_chiral];noncomm_ring
theorem c_negative {s c:V}(hs:chirality*ᵥ s=s)(hc:c= -(J0*ᵥ s)):chirality*ᵥ c= -c:=by
 rw [hc,Matrix.mulVec_neg,Matrix.mulVec_mulVec,show chirality*J0= -(J0*chirality) from J_chiral 2 1 0,
 Matrix.neg_mulVec,←Matrix.mulVec_mulVec,hs]
#print axioms seed_graph
#print axioms c_negative
end AdS5CFT4.SUSY.DGRT
