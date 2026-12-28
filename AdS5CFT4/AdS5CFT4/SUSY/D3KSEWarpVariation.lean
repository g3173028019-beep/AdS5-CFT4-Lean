import AdS5CFT4.SUSY.D3KSEWarpSpinConnection
import AdS5CFT4.SUSY.D3KSEWarpFlux
/-! Actual original constant-dilaton IIB RR gravitino
variation of the full warped D3, in physical normalization
δψ=∇ε+(i/16) Fslash Γ_M ε. On positive Weyl, self-dual
five-form doubles the electric contribution on Γ_M ε.
All four world and six transverse channels are evaluated. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Finset
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open AdS5CFT4.SUSY.D3WarpKSE
open Ix
def rrTerm(h:Fin 6→ℝ)(G:M32):M32:=(Complex.I/16) • (physicalSlash h*G)
lemma P_odd(i:Fin 4):chirality*P i= -(P i*chirality):=chirality_anti10 _
lemma N_odd(a:Fin 6):chirality*N a= -(N a*chirality):=chirality_anti10 _
lemma rr_reduce(h:Fin 6→ℝ)(G:M32)(odd:chirality*G= -(G*chirality))(v:V32)(C:chirality*ᵥ v=v):
 rrTerm h G*ᵥ v=(-Complex.I/2) • ((W*slash h*G)*ᵥ v):=by
 have F:(1-chirality)*ᵥ (G*ᵥ v)=(2:ℂ) • (G*ᵥ v):=by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,odd,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,C,sub_neg_eq_add,two_smul]
 rw [rrTerm,physical_RR_slash,smul_mul_assoc,smul_smul,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,
  ←Matrix.mulVec_mulVec,F,Matrix.mulVec_smul,Matrix.mulVec_mulVec,smul_smul]
 congr 1
 ring
lemma WslashP(h:Fin 6→ℝ)(i:Fin 4):W*slash h*P i=P i*slash h*W:=by
 calc
  _=W*(slash h*P i):=by noncomm_ring
  _= -(W*(P i*slash h)):=by rw [show slash h*P i= -(P i*slash h) by rw [P_slash,neg_neg],mul_neg]
  _=P i*slash h*W:=by rw [←mul_assoc,W_anti,neg_mul,neg_neg,mul_assoc,W_slash,←mul_assoc]
lemma WslashN(h:Fin 6→ℝ)(a:Fin 6):W*slash h*N a=slash h*N a*W:=by rw [W_slash,mul_assoc,W_comm,←mul_assoc]
lemma rr_world(h:Fin 6→ℝ)(i:Fin 4)(v:V32)(C:chirality*ᵥ v=v):
 rrTerm h (P i)*ᵥ v=(-1/2:ℂ) • ((P i*slash h)*ᵥ (gate*ᵥ v)):=by
 rw [rr_reduce h _ (P_odd i) v C,WslashP,gate,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,smul_smul]
 congr 1;ring
lemma rr_trans(h:Fin 6→ℝ)(a:Fin 6)(v:V32)(C:chirality*ᵥ v=v):
 rrTerm h (N a)*ᵥ v=(-1/2:ℂ) • ((slash h*N a)*ᵥ (gate*ᵥ v)):=by
 rw [rr_reduce h _ (N_odd a) v C,WslashN,gate,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,smul_smul]
 congr 1;ring
lemma N_cliff(a b:Fin 6):N a*N b+N b*N a=if a=b then (2:ℂ) • (1:M32) else 0:=by
 by_cases E:a=b
 · subst b;rw [N_sq,if_pos rfl,two_smul]
 · rw [if_neg E,N_anti a b E,neg_add_cancel]
lemma slash_N_cliff(h:Fin 6→ℝ)(a:Fin 6):N a*slash h+slash h*N a=(2*(h a:ℂ)) • (1:M32):=by
 unfold slash
 simp_rw [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,←sum_add_distrib,←smul_add,N_cliff,smul_ite,smul_zero,smul_smul]
 simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [mul_comm]
theorem world_gate_cancel(A:ℝ)(d:Fin 6→ℝ)(i:Fin 4)(v:V32)(C:chirality*ᵥ v=v)(H:gate*ᵥ v= -v):
 (spinRead A d (p i)+rrTerm (hgrad A d) (P i))*ᵥ v=0:=by
 rw [Matrix.add_mulVec,world_spin,Matrix.smul_mulVec,rr_world _ _ _ C,H,Matrix.mulVec_neg,smul_neg]
 abel
theorem transverse_gate_reduce(A:ℝ)(d:Fin 6→ℝ)(a:Fin 6)(v:V32)(C:chirality*ᵥ v=v)(H:gate*ᵥ v= -v):
 (spinRead A d (t a)+rrTerm (hgrad A d) (N a))*ᵥ v=(hgrad A d a/2:ℝ) • v:=by
 rw [Matrix.add_mulVec,transverse_spin,Matrix.smul_mulVec,Matrix.sub_mulVec,rr_trans _ _ _ C,H,Matrix.mulVec_neg,smul_neg]
 calc
  _=(1/4:ℂ) • ((N a*slash (hgrad A d))*ᵥ v+(slash (hgrad A d)*N a)*ᵥ v):=by module
  _=(1/4:ℂ) • ((N a*slash (hgrad A d)+slash (hgrad A d)*N a)*ᵥ v):=by rw [Matrix.add_mulVec]
  _=_:=by
   rw [slash_N_cliff,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]
   rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
   congr 1
   push_cast;ring <;>rfl
#print axioms rr_reduce
#print axioms world_gate_cancel
#print axioms transverse_gate_reduce
end AdS5CFT4.SUSY.IIBSpin.WarpD3
