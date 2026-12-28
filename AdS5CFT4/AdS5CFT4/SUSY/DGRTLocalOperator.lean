import AdS5CFT4.SUSY.DGRTGateAlgebra

/-! Giombi–Pestun arXiv:0906.1572 §3.1. The genuine local
operator polarization R(x)+i R4 on the unit S² is examined with
the same Wilson-loop conformal parameter, not merely its free
two-point contraction. We select a common supercharge valid for
all such points. The four axes are internal scalar labels. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin EuInstanton

def R4:M32:=EΓ (.inr 3)
def W:M32:=G 0*G 1*G 2
def L:M32:=R4*W
lemma R4_sq:R4*R4=1:=EΓ_sq _
lemma R4_G(i:Fin 3):R4*G i= -(G i*R4):=by unfold R4 G;exact EΓ_anti _ _ (by simp)
lemma R4_R(i:Fin 3):R4*R i= -(R i*R4):=by
 unfold R4 R
 apply EΓ_anti
 intro h
 have E:(3:Fin 5)=Fin.castLE (by decide:3≤5) i:=Sum.inr.inj h
 have E':3=i.val:=congrArg Fin.val E
 omega
lemma R_W(i:Fin 3):R i*W= -(W*R i):=by
 unfold W
 calc
  _=(R i*G 0)*G 1*G 2:=by noncomm_ring
  _= -(G 0*(R i*G 1)*G 2):=by rw [RG_anti];noncomm_ring
  _=G 0*G 1*(R i*G 2):=by rw [RG_anti];noncomm_ring
  _=_:=by rw [RG_anti];noncomm_ring
lemma R4_W:R4*W= -(W*R4):=by
 unfold W
 calc
  _=(R4*G 0)*G 1*G 2:=by noncomm_ring
  _= -(G 0*(R4*G 1)*G 2):=by rw [R4_G];noncomm_ring
  _=G 0*G 1*(R4*G 2):=by rw [R4_G];noncomm_ring
  _=_:=by rw [R4_G];noncomm_ring
lemma rs_W(x:X):rs x*W= -(W*rs x):=by
 unfold rs
 simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,R_W,smul_neg,Finset.sum_neg_distrib]
lemma L_R(i:Fin 3):L*R i=R i*L:=by
 unfold L
 rw [mul_assoc,show W*R i= -(R i*W) by rw [R_W,neg_neg],mul_neg,←mul_assoc,R4_R,neg_mul,neg_neg,mul_assoc]
lemma L_rs(x:X):L*rs x=rs x*L:=by
 unfold rs
 simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,L_R]
lemma G0_J0:G 0*J0= - (Complex.I • (W*R 0)):=by
 unfold J0 J W
 rw [mul_smul_comm,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [show G 0*(G 2*G 1*R 0)=G 0*(G 2*G 1)*R 0 by noncomm_ring,G_anti 2 1 (by decide)]
 noncomm_ring
lemma G1_J1:G 1*J1= -(Complex.I • (W*R 1)):=by
 unfold J1 J W
 rw [mul_smul_comm,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [show G 1*(G 0*G 2*R 1)=(G 1*G 0)*G 2*R 1 by noncomm_ring,G_anti 1 0 (by decide)]
 noncomm_ring
lemma G2_J2:G 2*J2= -(Complex.I • (W*R 2)):=by
 unfold J2 J W
 rw [mul_smul_comm,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [show G 2*(G 1*G 0*R 2)=(G 2*G 1)*G 0*R 2 by noncomm_ring,G_anti 2 1 (by decide)]
 rw [show -(G 1*G 2)*G 0*R 2= -(G 1*(G 2*G 0)*R 2) by noncomm_ring,G_anti 2 0 (by decide)]
 rw [show -(G 1*-(G 0*G 2)*R 2)=(G 1*G 0)*G 2*R 2 by noncomm_ring,G_anti 1 0 (by decide)]
 noncomm_ring

lemma seed_wave {s c:V}(h:seed s c)(x:X):xs x*ᵥ c= Complex.I • ((W*rs x)*ᵥ s):=by
 have H0: c= -(J0*ᵥ s):=(gate_iff (by decide:(2:Fin 3)≠1) s c).mp h.1
 have H1':c= -(J1*ᵥ s):=(gate_iff (by decide:(0:Fin 3)≠2) s c).mp h.2.1
 have H2':c= -(J2*ᵥ s):=(gate_iff (by decide:(1:Fin 3)≠0) s c).mp h.2.2
 have E0:G 0*ᵥ c=Complex.I • ((W*R 0)*ᵥ s):=by rw [H0,Matrix.mulVec_neg,Matrix.mulVec_mulVec,G0_J0,Matrix.neg_mulVec,Matrix.smul_mulVec,neg_neg]
 have E1:G 1*ᵥ c=Complex.I • ((W*R 1)*ᵥ s):=by rw [H1',Matrix.mulVec_neg,Matrix.mulVec_mulVec,G1_J1,Matrix.neg_mulVec,Matrix.smul_mulVec,neg_neg]
 have E2:G 2*ᵥ c=Complex.I • ((W*R 2)*ᵥ s):=by rw [H2',Matrix.mulVec_neg,Matrix.mulVec_mulVec,G2_J2,Matrix.neg_mulVec,Matrix.smul_mulVec,neg_neg]
 unfold xs rs
 simp only [Fin.sum_univ_three,Matrix.add_mulVec,Matrix.smul_mulVec,mul_add,mul_smul_comm,smul_add,smul_smul,E0,E1,E2]
 module

def localVariation(x:X)(s c:V):V:=(rs x+Complex.I • R4)*ᵥ wave x s c
theorem actual_local {s c:V}(h:seed s c){x:X}(hx:dot x x=1):
 localVariation x s c=rs x*ᵥ (s-L*ᵥ s)+Complex.I • ((R4-W)*ᵥ s):=by
 unfold localVariation wave
 rw [seed_wave h]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
   smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,Matrix.mulVec_sub,Matrix.sub_mulVec]
 have E:rs x*(W*rs x)= -W:=by
  rw [←mul_assoc,rs_W,neg_mul,mul_assoc,rs_sq,hx,Complex.ofReal_one,one_smul,mul_one]
 rw [add_mul,E,smul_mul_assoc,←mul_assoc,show R4*W=L from rfl,L_rs]
 simp only [Matrix.add_mulVec,Matrix.neg_mulVec,Matrix.smul_mulVec,smul_add,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,smul_sub]
 abel
lemma local_even_iff(s:V):R4*ᵥ s=W*ᵥ s↔L*ᵥ s=s:=by
 constructor
 · intro E
   have H:=congrArg (fun v:V=>R4*ᵥ v) E
   rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,R4_sq,Matrix.one_mulVec,←L,eq_comm] at H
 · intro E
   have H:=congrArg (fun v:V=>R4*ᵥ v) E
   rw [Matrix.mulVec_mulVec,L,←mul_assoc,R4_sq,one_mul] at H
   exact H.symm

theorem common_local_iff {s c:V}(h:seed s c):
 (∀x:X,dot x x=1→localVariation x s c=0)↔L*ᵥ s=s:=by
 constructor
 · intro H
   have P:=H (e 0) (by norm_num [dot,e])
   have N:=H (-(e 0)) (by rw [dot_self_neg];norm_num [dot,e])
   rw [actual_local h (by norm_num [dot,e])] at P
   rw [actual_local h (by rw [dot_self_neg];norm_num [dot,e]),rs_neg,Matrix.neg_mulVec] at N
   have E:(2:ℂ) • (Complex.I • ((R4-W)*ᵥ s))=0:=by
    rw [two_smul,show Complex.I • ((R4-W)*ᵥ s)+Complex.I • ((R4-W)*ᵥ s)= (rs (e 0)*ᵥ (s-L*ᵥ s)+Complex.I • ((R4-W)*ᵥ s))+
        (-(rs (e 0)*ᵥ (s-L*ᵥ s))+Complex.I • ((R4-W)*ᵥ s)) by abel,P,N,add_zero]
   have D:Complex.I • ((R4-W)*ᵥ s)=0:=(smul_eq_zero.mp E).resolve_left (by norm_num)
   have F:(R4-W)*ᵥ s=0:=(smul_eq_zero.mp D).resolve_left Complex.I_ne_zero
   apply (local_even_iff s).mp
   rw [Matrix.sub_mulVec] at F
   exact sub_eq_zero.mp F
 · intro H x hx
   rw [actual_local h hx,H,sub_self,Matrix.mulVec_zero,zero_add,Matrix.sub_mulVec,(local_even_iff s).mpr H,sub_self,smul_zero]

#print axioms seed_wave
#print axioms actual_local
#print axioms common_local_iff
end AdS5CFT4.SUSY.DGRT
