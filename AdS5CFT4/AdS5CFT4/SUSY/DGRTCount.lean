import AdS5CFT4.SUSY.DGRTGateAlgebra
import Mathlib.LinearAlgebra.Trace

/-! Count the genuine solution space as a rank-four joint spectral
projection. We use the trace of the actual 32-component projector,
not the number of displayed Clifford constraints alone. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin

lemma trace_anti {A B:M32}(sq:B*B=1)(anti:B*A= -(A*B)):Matrix.trace A=0:=by
 have H:Matrix.trace ((B*A)*B)=Matrix.trace A:=by
  rw [Matrix.trace_mul_comm,←mul_assoc,sq,one_mul]
 have E:Matrix.trace ((B*A)*B)= -Matrix.trace A:=by
  rw [anti,neg_mul,mul_assoc,sq,mul_one,Matrix.trace_neg]
 have F:=H.symm.trans E
 linear_combination (F)/2

lemma trace_H1:Matrix.trace H1=0:=trace_anti (G_sq 1) G1_H1
lemma trace_H2:Matrix.trace H2=0:=trace_anti (G_sq 2) G2_H2
lemma trace_H12:Matrix.trace (H1*H2)=0:=by
 apply trace_anti (G_sq 1)
 rw [←mul_assoc,G1_H1,neg_mul,mul_assoc,G1_H2,←mul_assoc]
lemma trace_C:Matrix.trace chirality=0:=trace_anti K_sq K_C
lemma trace_C1:Matrix.trace (chirality*H1)=0:=by
 apply trace_anti K_sq
 rw [←mul_assoc,K_C,neg_mul,mul_assoc,K_H1,←mul_assoc]
lemma trace_C2:Matrix.trace (chirality*H2)=0:=by
 apply trace_anti K_sq
 rw [←mul_assoc,K_C,neg_mul,mul_assoc,K_H2,←mul_assoc]
lemma trace_C12:Matrix.trace (chirality*H1*H2)=0:=by
 apply trace_anti K_sq
 calc
  _=(K*chirality)*H1*H2:=by noncomm_ring
  _= -(chirality*(K*H1)*H2):=by rw [K_C];noncomm_ring
  _= -(chirality*H1*(K*H2)):=by rw [K_H1];noncomm_ring
  _=_:=by rw [K_H2];noncomm_ring

def proj(A:M32):M32:=(1/2:ℂ) • (1+A)
def joint:M32:=proj chirality*proj H1*proj H2
lemma proj_gate {A:M32}(sq:A*A=1):A*proj A=proj A:=by
 unfold proj
 rw [mul_smul_comm,mul_add,mul_one,sq,add_comm]
lemma gate_proj_comm {A B:M32}(h:A*B=B*A):A*proj B=proj B*A:=by
 unfold proj
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,h]
lemma C_joint:chirality*joint=joint:=by
 unfold joint
 rw [←mul_assoc,←mul_assoc,proj_gate C_sq]
lemma H1_joint:H1*joint=joint:=by
 unfold joint
 calc
  _=(H1*proj chirality)*proj H1*proj H2:=by noncomm_ring
  _=proj chirality*(H1*proj H1)*proj H2:=by rw [gate_proj_comm C_H1.symm];noncomm_ring
  _=_:=by rw [proj_gate H1_sq]
lemma H2_joint:H2*joint=joint:=by
 unfold joint
 calc
  _=(H2*proj chirality)*proj H1*proj H2:=by noncomm_ring
  _=proj chirality*(H2*proj H1)*proj H2:=by rw [gate_proj_comm C_H2.symm];noncomm_ring
  _=proj chirality*proj H1*(H2*proj H2):=by rw [gate_proj_comm H_comm.symm];noncomm_ring
  _=_:=by rw [proj_gate H2_sq]
lemma proj_fix{A:M32}{v:V}(h:A*ᵥ v=v):proj A*ᵥ v=v:=by
 unfold proj
 rw [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,h,←two_smul ℂ v,smul_smul]
 norm_num

def selected:Submodule ℂ V where
 carrier:={s | chirality*ᵥ s=s ∧ H1*ᵥ s=s ∧ H2*ᵥ s=s}
 zero_mem':=by simp
 add_mem':=by
  intro x y hx hy
  change (_=x ∧ _=x ∧ _=x) at hx
  change (_=y ∧ _=y ∧ _=y) at hy
  change (_=x+y ∧ _=x+y ∧ _=x+y)
  simp [Matrix.mulVec_add,hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2]
 smul_mem':=by
  intro r x hx
  change (_=x ∧ _=x ∧ _=x) at hx
  change (_=r • x ∧ _=r • x ∧ _=r • x)
  simp [Matrix.mulVec_smul,hx.1,hx.2.1,hx.2.2]
lemma joint_projector:LinearMap.IsProj selected joint.mulVecLin:=by
 constructor
 · intro v
   change (chirality*ᵥ (joint*ᵥ v)=joint*ᵥ v ∧ H1*ᵥ (joint*ᵥ v)=joint*ᵥ v ∧ H2*ᵥ (joint*ᵥ v)=joint*ᵥ v)
   rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,C_joint,H1_joint,H2_joint]
   exact ⟨rfl,rfl,rfl⟩
 · intro s h
   change (chirality*ᵥ s=s ∧ H1*ᵥ s=s ∧ H2*ᵥ s=s) at h
   change joint*ᵥ s=s
   rw [joint,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,proj_fix h.2.2,proj_fix h.2.1,proj_fix h.1]
lemma joint_trace:Matrix.trace joint=4:=by
 unfold joint proj
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,smul_eq_mul,
   mul_add,add_mul,mul_one,one_mul,Matrix.trace_add,←mul_assoc,trace_H1,trace_H2,trace_H12,trace_C,trace_C1,trace_C2,trace_C12]
 norm_num [Matrix.trace_one,S16,S32]
theorem selected_dim:Module.finrank ℂ selected=4:=by
 have E:=joint_projector.trace
 rw [Matrix.trace_mulVecLin_eq,joint_trace] at E
 exact_mod_cast E.symm

def fullSeed:Submodule ℂ (V×V) where
 carrier:={p | p.1∈selected∧p.2= -(J0*ᵥ p.1)}
 zero_mem':=by simp
 add_mem':=by
  rintro ⟨s,c⟩ ⟨u,v⟩ ⟨hs,hc⟩ ⟨hu,hv⟩
  change c= -(J0*ᵥ s) at hc
  change v= -(J0*ᵥ u) at hv
  refine ⟨selected.add_mem hs hu,?_⟩
  change c+v= -(J0*ᵥ (s+u))
  rw [hc,hv,Matrix.mulVec_add,neg_add]
 smul_mem':=by
  rintro a ⟨s,c⟩ ⟨hs,hc⟩
  change c= -(J0*ᵥ s) at hc
  refine ⟨selected.smul_mem a hs,?_⟩
  change a • c= -(J0*ᵥ (a • s))
  rw [hc,Matrix.mulVec_smul,smul_neg]
def seedEquiv:fullSeed ≃ₗ[ℂ] selected where
 toFun p:=⟨p.val.1,p.property.1⟩
 invFun s:=⟨(s.val,-(J0*ᵥ s.val)),s.property,rfl⟩
 left_inv p:=Subtype.ext (Prod.ext rfl p.property.2.symm)
 right_inv s:=Subtype.ext rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem full_charges_dim:Module.finrank ℂ fullSeed=4:=by rw [seedEquiv.finrank_eq,selected_dim]
theorem physical_iff(p:V×V):p∈fullSeed↔
 chirality*ᵥ p.1=p.1∧chirality*ᵥ p.2= -p.2∧universal p.1 p.2:=by
 change ((chirality*ᵥ p.1=p.1∧H1*ᵥ p.1=p.1∧H2*ᵥ p.1=p.1)∧p.2= -(J0*ᵥ p.1))↔_
 rw [universal_iff_seed,seed_graph]
 constructor
 · rintro ⟨⟨hs,h1,h2⟩,hc⟩
   exact ⟨hs,c_negative hs hc,hc,h1,h2⟩
 · rintro ⟨hs,_,hc,h1,h2⟩
   exact ⟨⟨hs,h1,h2⟩,hc⟩
#print axioms joint_projector
#print axioms full_charges_dim
#print axioms physical_iff
end AdS5CFT4.SUSY.DGRT
