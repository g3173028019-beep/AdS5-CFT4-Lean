import AdS5CFT4.SUSY.CuspGramRank

/-! Reusable projection onto a positive Weyl eigenspace with two
commuting even involutions. If one is the identity we obtain the
single-plane case. The rank is computed by the measured trace of
the actual matrix, not by assuming independent constraints. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.WilsonCusp
open IIBSpin
open DGRT (trace_anti proj proj_gate gate_proj_comm proj_fix C_sq)

def fixedSpace(A B:M32):Submodule ℂ V:=
 LinearMap.ker (chirality.mulVecLin-LinearMap.id) ⊓
 (LinearMap.ker (A.mulVecLin-LinearMap.id) ⊓ LinearMap.ker (B.mulVecLin-LinearMap.id))
lemma fix_mem(A B:M32)(v:V):v∈fixedSpace A B↔chirality*ᵥ v=v∧A*ᵥ v=v∧B*ᵥ v=v:=by
 simp [fixedSpace,LinearMap.mem_ker,Matrix.mulVecLin_apply,sub_eq_zero]
def project(A B:M32):M32:=proj chirality*proj A*proj B
lemma project_C(A B:M32):chirality*project A B=project A B:=by
 unfold project
 rw [←mul_assoc,←mul_assoc,proj_gate C_sq]
lemma project_A {A B:M32}(h:A*A=1)(hC:chirality*A=A*chirality):A*project A B=project A B:=by
 unfold project
 calc
  _=(A*proj chirality)*proj A*proj B:=by noncomm_ring
  _=proj chirality*(A*proj A)*proj B:=by rw [gate_proj_comm hC.symm];noncomm_ring
  _=_:=by rw [proj_gate h]
lemma project_B {A B:M32}(h:B*B=1)(hC:chirality*B=B*chirality)(hAB:A*B=B*A):B*project A B=project A B:=by
 unfold project
 calc
  _=(B*proj chirality)*proj A*proj B:=by noncomm_ring
  _=proj chirality*(B*proj A)*proj B:=by rw [gate_proj_comm hC.symm];noncomm_ring
  _=proj chirality*proj A*(B*proj B):=by rw [gate_proj_comm hAB.symm];noncomm_ring
  _=_:=by rw [proj_gate h]
theorem project_isProj {A B:M32}(ha:A*A=1)(hb:B*B=1)(hca:chirality*A=A*chirality)
 (hcb:chirality*B=B*chirality)(hab:A*B=B*A):LinearMap.IsProj (fixedSpace A B) (project A B).mulVecLin:=by
 constructor
 · intro v
   change project A B*ᵥ v∈fixedSpace A B
   rw [fix_mem,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,project_C,project_A ha hca,project_B hb hcb hab]
   exact ⟨rfl,rfl,rfl⟩
 · intro v h
   rw [fix_mem] at h
   change project A B*ᵥ v=v
   rw [project,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,proj_fix h.2.2,proj_fix h.2.1,proj_fix h.1]

theorem project_trace(A B:M32):Matrix.trace (project A B)=
 (Matrix.trace (1:M32)+Matrix.trace chirality+Matrix.trace A+Matrix.trace B+
 Matrix.trace (chirality*A)+Matrix.trace (chirality*B)+Matrix.trace (A*B)+Matrix.trace (chirality*A*B))/8:=by
 unfold project proj
 simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,mul_add,add_mul,mul_one,one_mul,Matrix.trace_add,←mul_assoc]
 ring

theorem fixed_rank {A B:M32}(ha:A*A=1)(hb:B*B=1)(hca:chirality*A=A*chirality)
 (hcb:chirality*B=B*chirality)(hab:A*B=B*A):
 (Module.finrank ℂ (fixedSpace A B):ℂ)=Matrix.trace (project A B):=by
 have H:=(project_isProj ha hb hca hcb hab).trace
 rw [Matrix.trace_mulVecLin_eq] at H
 exact H.symm
#print axioms project_isProj
#print axioms project_trace
#print axioms fixed_rank
end AdS5CFT4.SUSY.WilsonCusp
