import AdS5CFT4.SUSY.D3KSEWarpSolution
import AdS5CFT4.SUSY.DInstantonEuclideanSlash
/-! Necessary D3 projector for translation-independent
worldvolume KSE at a nonzero real transverse warp gradient.
No claim of global completeness for x-dependent solutions. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open AdS5CFT4.SUSY.D3WarpKSE
open Ix
def embedN(h:Fin 6→ℝ):I10→ℝ:=Sum.elim ![0,0,0,0,h 0] ![h 1,h 2,h 3,h 4,h 5]
lemma embed_read(h:Fin 6→ℝ)(a:Fin 6):embedN h (nid a)=h a:=by fin_cases a <;>rfl
lemma embed_ne(h:Fin 6→ℝ)(E:h≠0):embedN h≠0:=by
 intro H
 apply E
 funext a
 have F:=congrFun H (nid a)
 rw [embed_read] at F
 exact F
lemma slash_embed(h:Fin 6→ℝ):EuInstanton.slash (embedN h)=slash h:=by
 unfold EuInstanton.slash slash
 rw [Fintype.sum_sum_type]
 simp [embedN,EuInstanton.EΓ,N,nid,Janus.ji,Fin.sum_univ_succ]
lemma slash_injective(h:Fin 6→ℝ)(E:h≠0):Function.Injective (fun v:V32=>slash h*ᵥ v):=by
 intro v w H
 change slash h*ᵥ v=slash h*ᵥ w at H
 have F:EuInstanton.slash (embedN h)*ᵥ (v-w)=0:=by rw [slash_embed,Matrix.mulVec_sub,H,sub_self]
 exact sub_eq_zero.mp ((EuInstanton.slash_kernel _ (embed_ne h E) _).mp F)
lemma world_full_formula(A:ℝ)(d:Fin 6→ℝ)(v:V32)(C:chirality*ᵥ v=v):
 (spinRead A d (p 0)+rrTerm (hgrad A d) (P 0))*ᵥ v=
 (-1/2:ℂ) • ((P 0*slash (hgrad A d))*ᵥ (v+gate*ᵥ v)):=by
 rw [Matrix.add_mulVec,world_spin,Matrix.smul_mulVec,rr_world _ _ _ C,Matrix.mulVec_add,smul_add]
theorem translation_invariant_gate_iff(A:ℝ)(d:Fin 6→ℝ)(v:V32)(C:chirality*ᵥ v=v)(H:hgrad A d≠0):
 (spinRead A d (p 0)+rrTerm (hgrad A d) (P 0))*ᵥ v=0↔gate*ᵥ v= -v:=by
 rw [world_full_formula _ _ _ C]
 constructor
 · intro E
   have F:((P 0*slash (hgrad A d))*ᵥ (v+gate*ᵥ v))=0:=(smul_eq_zero.mp E).resolve_left (by norm_num)
   have J:=congrArg (fun x:V32=>P 0*ᵥ x) F
   rw [Matrix.mulVec_mulVec,←mul_assoc,P0_sq,neg_mul,one_mul,Matrix.neg_mulVec,Matrix.mulVec_zero,neg_eq_zero] at J
   have K:=slash_injective _ H (J.trans (Matrix.mulVec_zero _).symm)
   exact eq_neg_of_add_eq_zero_right K
 · intro E;rw [E,add_neg_cancel,Matrix.mulVec_zero,smul_zero]
#print axioms translation_invariant_gate_iff
end AdS5CFT4.SUSY.IIBSpin.WarpD3
