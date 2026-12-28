import AdS5CFT4.SUSY.DGRTCount
import AdS5CFT4.SUSY.DGRTLocalOperator

/-! Independent additional local-polarization gate. The genuine
joint Wilson seed space has dimension four. An explicit even
Clifford involution commutes with its three gates and exchanges the
two L eigenvalues, giving two common complex seeds. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin EuInstanton

lemma W_sq:W*W= -1:=by
 unfold W
 calc
  _=G 0*(G 1*G 2*G 0)*(G 1*G 2):=by noncomm_ring
  _=(G 0*G 0)*((G 1*G 2)*(G 1*G 2)):=by
   have H:G 1*G 2*G 0=G 0*(G 1*G 2):=by
    rw [mul_assoc,G_anti 2 0 (by decide),mul_neg,←mul_assoc,G_anti 1 0 (by decide),neg_mul,neg_neg,mul_assoc]
   rw [H];noncomm_ring
  _=_:=by rw [G_sq,bivector_sq (by decide:(1:Fin 3)≠2),one_mul]
lemma L_sq:L*L=1:=by
 unfold L
 calc
  _=R4*(W*R4)*W:=by noncomm_ring
  _= -((R4*R4)*(W*W)):=by rw [show W*R4= -(R4*W) by rw [R4_W,neg_neg]];noncomm_ring
  _=_:=by rw [R4_sq,W_sq,one_mul,neg_neg]
lemma C_R4:chirality*R4= -(R4*chirality):=e_chiral _
lemma C_W:chirality*W= -(W*chirality):=by
 unfold W
 calc
  _=(chirality*G 0)*G 1*G 2:=by noncomm_ring
  _= -(G 0*(chirality*G 1)*G 2):=by rw [G_chiral];noncomm_ring
  _=G 0*G 1*(chirality*G 2):=by rw [G_chiral];noncomm_ring
  _=_:=by rw [G_chiral];noncomm_ring
lemma L_C:L*chirality=chirality*L:=by
 unfold L
 symm
 rw [←mul_assoc,C_R4,neg_mul,mul_assoc,C_W,mul_neg,neg_neg,←mul_assoc]
lemma W_G(i:Fin 3):W*G i=G i*W:=by
 fin_cases i
 all_goals unfold W
 · change G 0*G 1*G 2*G 0=G 0*(G 0*G 1*G 2)
   calc
    _=G 0*G 1*(G 2*G 0):=by noncomm_ring
    _= -(G 0*(G 1*G 0)*G 2):=by rw [G_anti 2 0 (by decide)];noncomm_ring
    _=_:=by rw [G_anti 1 0 (by decide)];noncomm_ring
 · change G 0*G 1*G 2*G 1=G 1*(G 0*G 1*G 2)
   calc
    _=G 0*G 1*(G 2*G 1):=by noncomm_ring
    _= -(G 0*(G 1*G 1)*G 2):=by rw [G_anti 2 1 (by decide)];noncomm_ring
    _= (G 1*G 0)*G 1*G 2:=by rw [G_anti 1 0 (by decide)];noncomm_ring
    _=_:=by noncomm_ring
 · change G 0*G 1*G 2*G 2=G 2*(G 0*G 1*G 2)
   rw [mul_assoc,G_sq,mul_one]
   have E:G 2*(G 0*G 1)= (G 0*G 1)*G 2:=by
    rw [←mul_assoc,G_anti 2 0 (by decide),neg_mul,mul_assoc,G_anti 2 1 (by decide),mul_neg,neg_neg,←mul_assoc]
   rw [←mul_assoc,E,mul_assoc,G_sq,mul_one]
lemma L_G(i:Fin 3):L*G i= -(G i*L):=by
 unfold L
 rw [mul_assoc,W_G,←mul_assoc,R4_G,neg_mul,mul_assoc]
lemma L_P(i:Fin 3):L*P i= -(P i*L):=by
 unfold P
 rw [mul_smul_comm,smul_mul_assoc,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,L_G,neg_mul,mul_assoc,L_R,←mul_assoc]
lemma L_H1:L*H1=H1*L:=by
 rw [H1_eq,←mul_assoc,L_P,neg_mul,mul_assoc,L_P,mul_neg,neg_neg,←mul_assoc]
lemma L_H2:L*H2=H2*L:=by
 rw [H2_eq,←mul_assoc,L_P,neg_mul,mul_assoc,L_P,mul_neg,neg_neg,←mul_assoc]
lemma R4_P(i:Fin 3):R4*P i=P i*R4:=by
 unfold P
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,R4_G,neg_mul,mul_assoc,R4_R,mul_neg,neg_neg,←mul_assoc]
lemma R4_H1:R4*H1=H1*R4:=by rw [H1_eq,←mul_assoc,R4_P,mul_assoc,R4_P,←mul_assoc]
lemma R4_H2:R4*H2=H2*R4:=by rw [H2_eq,←mul_assoc,R4_P,mul_assoc,R4_P,←mul_assoc]
lemma R4_L:R4*L= -(L*R4):=by
 unfold L
 rw [←mul_assoc,R4_sq,one_mul,mul_assoc,show W*R4= -(R4*W) by rw [R4_W,neg_neg],mul_neg,neg_neg,←mul_assoc,R4_sq,one_mul]
lemma K_R4:K*R4= -(R4*K):=by unfold K R4;exact EΓ_anti _ _ (by simp)
lemma K_W:K*W= -(W*K):=by
 unfold W
 calc
  _=(K*G 0)*G 1*G 2:=by noncomm_ring
  _= -(G 0*(K*G 1)*G 2):=by rw [K_G];noncomm_ring
  _=G 0*G 1*(K*G 2):=by rw [K_G];noncomm_ring
  _=_:=by rw [K_G];noncomm_ring
lemma K_L:K*L=L*K:=by
 unfold L
 rw [←mul_assoc,K_R4,neg_mul,mul_assoc,K_W,mul_neg,neg_neg,←mul_assoc]
def flip:M32:=Complex.I • (K*R4)
lemma flip_sq:flip*flip=1:=by
 unfold flip
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -(K*(R4*K)*R4):=by noncomm_ring
  _=(K*K)*(R4*R4):=by rw [show R4*K= -(K*R4) by rw [K_R4,neg_neg]];noncomm_ring
  _=_:=by rw [K_sq,R4_sq,one_mul]
lemma flip_C:flip*chirality=chirality*flip:=by
 unfold flip
 rw [smul_mul_assoc,mul_smul_comm]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [mul_assoc,show R4*chirality= -(chirality*R4) by rw [C_R4,neg_neg],mul_neg,
   ←mul_assoc,K_C,neg_mul,neg_neg,mul_assoc]
lemma flip_H1:flip*H1=H1*flip:=by
 unfold flip
 rw [smul_mul_assoc,mul_smul_comm]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [mul_assoc,R4_H1,←mul_assoc,K_H1,mul_assoc]
lemma flip_H2:flip*H2=H2*flip:=by
 unfold flip
 rw [smul_mul_assoc,mul_smul_comm]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [mul_assoc,R4_H2,←mul_assoc,K_H2,mul_assoc]
lemma flip_L:flip*L= -(L*flip):=by
 unfold flip
 rw [smul_mul_assoc,mul_smul_comm,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [mul_assoc,R4_L,mul_neg,←mul_assoc,K_L,mul_assoc]

lemma gate_joint_comm {A:M32}(hC:A*chirality=chirality*A)(h1:A*H1=H1*A)(h2:A*H2=H2*A):
 A*joint=joint*A:=by
 unfold joint
 calc
  _=(A*proj chirality)*proj H1*proj H2:=by noncomm_ring
  _=proj chirality*(A*proj H1)*proj H2:=by rw [gate_proj_comm hC];noncomm_ring
  _=proj chirality*proj H1*(A*proj H2):=by rw [gate_proj_comm h1];noncomm_ring
  _=_:=by rw [gate_proj_comm h2];noncomm_ring
lemma L_joint:L*joint=joint*L:=gate_joint_comm L_C L_H1 L_H2
lemma flip_joint:flip*joint=joint*flip:=gate_joint_comm flip_C flip_H1 flip_H2
lemma trace_Ljoint:Matrix.trace (L*joint)=0:=by
 apply trace_anti flip_sq
 rw [←mul_assoc,flip_L,neg_mul,mul_assoc,flip_joint,←mul_assoc]
def localSelected:Submodule ℂ V:=selected ⊓ LinearMap.ker (L.mulVecLin-LinearMap.id)
def localJoint:M32:=proj L*joint
lemma local_mem(s:V):s∈localSelected↔s∈selected∧L*ᵥ s=s:=by
 change (s∈selected∧s∈LinearMap.ker (L.mulVecLin-LinearMap.id))↔_
 rw [LinearMap.mem_ker]
 simp only [LinearMap.sub_apply,Matrix.mulVecLin_apply,LinearMap.id_apply,sub_eq_zero]
theorem local_isProj:LinearMap.IsProj localSelected localJoint.mulVecLin:=by
 constructor
 · intro v
   change localJoint*ᵥ v∈localSelected
   rw [local_mem]
   refine ⟨?_,?_⟩
   · change (chirality*ᵥ (localJoint*ᵥ v)=localJoint*ᵥ v ∧H1*ᵥ (localJoint*ᵥ v)=localJoint*ᵥ v∧H2*ᵥ (localJoint*ᵥ v)=localJoint*ᵥ v)
     rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
     have E:{A:M32}→A*L=L*A→A*joint=joint→A*localJoint=localJoint:=by
      intro A h e
      unfold localJoint
      rw [←mul_assoc,gate_proj_comm h,mul_assoc,e]
     rw [E L_C.symm C_joint,E L_H1.symm H1_joint,E L_H2.symm H2_joint]
     exact ⟨rfl,rfl,rfl⟩
   · rw [Matrix.mulVec_mulVec,localJoint,←mul_assoc,proj_gate L_sq]
 · intro v hv
   rw [local_mem] at hv
   change localJoint*ᵥ v=v
   rw [localJoint,←Matrix.mulVec_mulVec]
   have E:joint*ᵥ v=v:=joint_projector.map_id v hv.1
   rw [E,proj_fix hv.2]
theorem local_selected_dim:Module.finrank ℂ localSelected=2:=by
 have E:=local_isProj.trace
 rw [Matrix.trace_mulVecLin_eq] at E
 have H:Matrix.trace localJoint=2:=by
  unfold localJoint proj
  rw [smul_mul_assoc,add_mul,one_mul,Matrix.trace_smul,Matrix.trace_add,joint_trace,trace_Ljoint]
  norm_num
 rw [H] at E
 exact_mod_cast E.symm
theorem local_selected_iff(s:V):s∈localSelected↔
 (∃c:V,(s,c)∈fullSeed ∧ ∀x:X,dot x x=1→localVariation x s c=0):=by
 rw [local_mem]
 constructor
 · rintro ⟨hs,hl⟩
   let c:= -(J0*ᵥ s)
   have F:(s,c)∈fullSeed:=⟨hs,rfl⟩
   have G:=((physical_iff _).mp F).2.2
   exact ⟨c,F,(common_local_iff ((universal_iff_seed _ _).mp G)).mpr hl⟩
 · rintro ⟨c,hc,h⟩
   have G:=((physical_iff _).mp hc).2.2
   exact ⟨hc.1,(common_local_iff ((universal_iff_seed _ _).mp G)).mp h⟩
#print axioms local_selected_dim
#print axioms local_selected_iff
end AdS5CFT4.SUSY.DGRT
