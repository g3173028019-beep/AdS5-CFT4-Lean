import AdS5CFT4.SUSY.RankWallClifford
/-! Both Weyl blocks of the actual D3-D5 projector. Unlike the
surface defect's two-AdS/two-sphere four-gamma matrix, the
one-AdS/three-internal operator has *opposite* sign on the
negative Weyl block. We retain this chirality distinction.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall
open SurfaceSUSY

def wallH16:M16:=aK (ga 3)*((-Complex.I) • sK (τ 0))*sK (τ 1*τ 2)
def swap16:M16:=aK (ga 3*ga 2)
lemma H_blocks:wallH=fromBlocks wallH16 0 0 (-wallH16):=by
 change (GA 3*GS 0)*(GS 1*GS 2)=_
 rw [GA,GS,GS,GS,ss]
 simp [oddA,oddS,evenS,Matrix.fromBlocks_multiply,wallH16,
  mul_smul_comm,smul_mul_assoc,neg_smul,Matrix.neg_mul,Matrix.mul_neg]
lemma swap_blocks:wallSwap=fromBlocks swap16 0 0 swap16:=by
 change GA 3*GA 2=_
 rw [GA,GA,aa];rfl
lemma H_left(v:V16):wallH *ᵥ left v=left (wallH16 *ᵥ v):=by
 rw [H_blocks]
 ext p;rcases p with p|p <;>simp [left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma H_right(v:V16):wallH *ᵥ right v= -right (wallH16 *ᵥ v):=by
 rw [H_blocks]
 ext p;rcases p with p|p <;>
 simp [right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.neg_apply,Pi.neg_apply,neg_mul,←Finset.sum_neg_distrib]
lemma swap_left(v:V16):wallSwap *ᵥ left v=left (swap16 *ᵥ v):=by
 rw [swap_blocks,equalBlock_left]
lemma H16_sq(v:V16):wallH16 *ᵥ (wallH16 *ᵥ v)=v:=by
 apply left_inj_real
 rw [←H_left,←H_left,Matrix.mulVec_mulVec,Hsquare,Matrix.one_mulVec]
lemma swap16_sq(v:V16):swap16 *ᵥ (swap16 *ᵥ v)= -v:=by
 apply left_inj_real
 rw [←swap_left,←swap_left,Matrix.mulVec_mulVec,swap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma H16_swap(v:V16):wallH16 *ᵥ (swap16 *ᵥ v)= -(swap16 *ᵥ (wallH16 *ᵥ v)):=by
 apply left_inj_real
 rw [←H_left,←swap_left,Matrix.mulVec_mulVec,Hswap_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,H_left,swap_left,left_neg]
lemma H16_real(v:V16):majorana16 (wallH16 *ᵥ v)=wallH16 *ᵥ majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,←H_left,Hreal,majorana_left,H_left]
lemma swap16_real(v:V16):majorana16 (swap16 *ᵥ v)=swap16 *ᵥ majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,←swap_left,swap_real,majorana_left,swap_left]

def realLinear16(A:M16)(h:∀v:V16,majorana16 (A *ᵥ v)=A *ᵥ majorana16 v):MWfixed→ₗ[ℝ]MWfixed where
 toFun v:=⟨A *ᵥ v.val,by change majorana16 (A *ᵥ v.val)=_;rw [h,MWfixed_condition]⟩
 map_add':=by
  intro u v;apply Subtype.ext
  change A *ᵥ (u.val+v.val)=A *ᵥ u.val+A *ᵥ v.val
  exact Matrix.mulVec_add _ _ _
 map_smul':=by
  intro r v;apply Subtype.ext
  change A *ᵥ (r • v.val)=r • (A *ᵥ v.val)
  exact Matrix.mulVec_smul _ _ _
def wallOp:=realLinear16 wallH16 H16_real
def swapOp:=realLinear16 swap16 swap16_real
lemma wallOp2(v:MWfixed):wallOp (wallOp v)=v:=by apply Subtype.ext;exact H16_sq _
lemma swapOp2(v:MWfixed):swapOp (swapOp v)= -v:=by apply Subtype.ext;exact swap16_sq _
lemma wallSwapOp(v:MWfixed):wallOp (swapOp v)= -swapOp (wallOp v):=by apply Subtype.ext;exact H16_swap _

#print axioms H_blocks
#print axioms H16_real
#print axioms H16_swap
end AdS5CFT4.SUSY.IIBSpin.RankWall
