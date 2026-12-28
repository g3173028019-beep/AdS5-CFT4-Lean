import AdS5CFT4.SUSY.SurfaceD3RadialSeeds
import AdS5CFT4.SUSY.SchurF1KappaSheet
/-! The constant D3 surface seed projector is literally the
negative of the same boundary four-gamma matrix that was
derived independently from the 4d SYM gaugino variation.
The chosen real equator is the same internal (8,9) Clifford
plane in the extrinsic north-chart spinor trivialization. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def eqτ:M:=Complex.I • (τ 3*τ 4)
lemma E_pair_tau:ep*aK (gLower 2*gLower 3)=(-Complex.I) • ar:=by
 have E:=E_NM 0
 rwa [n16,m16,mul_assoc,aK_mul,an_am] at E
lemma ER_pair:ar*ep=Complex.I • aK (gLower 2*gLower 3):=by
 rw [←E_R]
 calc
  _=Complex.I • (ep*(ep*aK (gLower 2*gLower 3))):=by
   rw [E_pair_tau,mul_smul_comm,smul_smul,show Complex.I*(-Complex.I)=1 by rw [mul_neg,Complex.I_mul_I,neg_neg],one_smul]
  _=_:=by rw [←mul_assoc,E_square,one_mul]
theorem actual_seed_gate:seedGate eqτ= -gwH16:=by
 rw [seedGate,w16,←mul_assoc,ER_pair,k16,eqτ,sK_smul,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 unfold gwH16
 have A:gLower 2=ga 2:=by norm_num [gLower,η]
 have B:gLower 3=ga 3:=by norm_num [gLower,η]
 rw [A,B]
lemma seed_gate_r(τs:M):seedGate τs*ar=ar*seedGate τs:=by
 rw [seedGate,mul_assoc,W_R,←mul_assoc]
lemma seedGate_eq(v:V16):seedGate eqτ *ᵥ v=v↔gwH16 *ᵥ v= -v:=by
 rw [actual_seed_gate,Matrix.neg_mulVec]
 exact neg_eq_iff_eq_neg
lemma pairA_axis_comm(i:Fin 5)(h2:i≠2)(h3:i≠3):
 (gLower 2*gLower 3)*gLower i=gLower i*(gLower 2*gLower 3):=by
 rw [mul_assoc,low_anti 3 i h3.symm,mul_neg,←mul_assoc,low_anti 2 i h2.symm,neg_mul,neg_neg,mul_assoc]
lemma gate_parallel(i:Fin 5)(h2:i≠2)(h3:i≠3):
 seedGate eqτ*aK (gLower i)=aK (gLower i)*seedGate eqτ:=by
 rw [seedGate,w16,←mul_assoc,ER_pair,k16,eqτ,sK_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
   Complex.I_mul_I,neg_one_smul,neg_mul,mul_neg]
 apply congrArg Neg.neg
 rw [mul_assoc,←crossK,←mul_assoc,aK_mul,pairA_axis_comm i h2 h3,←aK_mul,mul_assoc]

lemma rp_eig(f:V16):ar *ᵥ f1Rplus f=f1Rplus f:=by
 unfold f1Rplus
 change ar *ᵥ ((1/2:ℝ) • (f+ar *ᵥ f))=_
 rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,R_square,Matrix.one_mulVec,add_comm]
 rfl
lemma rm_eig(f:V16):ar *ᵥ f1Rminus f= -f1Rminus f:=by
 unfold f1Rminus
 change ar *ᵥ ((1/2:ℝ) • (f-ar *ᵥ f))=_
 rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_mulVec,R_square,Matrix.one_mulVec,←smul_neg,neg_sub]
 rfl
lemma rp_rm_sum(f:V16):f1Rplus f+f1Rminus f=f:=by unfold f1Rplus f1Rminus;module
lemma gate_rp(τs:M)(f:V16):seedGate τs *ᵥ f1Rplus f=f1Rplus (seedGate τs *ᵥ f):=by
 unfold f1Rplus
 change seedGate τs *ᵥ ((1/2:ℝ) • (f+ar *ᵥ f))=_
 rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,seed_gate_r,←Matrix.mulVec_mulVec]
 rfl
lemma gate_rm(τs:M)(f:V16):seedGate τs *ᵥ f1Rminus f=f1Rminus (seedGate τs *ᵥ f):=by
 unfold f1Rminus
 change seedGate τs *ᵥ ((1/2:ℝ) • (f-ar *ᵥ f))=_
 rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_mulVec,seed_gate_r,←Matrix.mulVec_mulVec]
 rfl
lemma seed_all(τs:M)(f:V16):seedGate τs *ᵥ f=f↔
 seedGate τs *ᵥ f1Rplus f=f1Rplus f ∧ seedGate τs *ᵥ f1Rminus f=f1Rminus f:=by
 constructor
 · intro E;rw [gate_rp,gate_rm,E]
   exact ⟨rfl,rfl⟩
 · rintro ⟨A,B⟩
   rw [←rp_rm_sum f,Matrix.mulVec_add,A,B]
#print axioms actual_seed_gate
#print axioms gate_parallel
#print axioms seed_all
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
