import AdS5CFT4.SUSY.SurfaceSUSYConformal
/-! The actual four-gamma Gukov–Witten projection and an exchange
operator between its two eigenspaces on the genuine Majorana-Weyl
real structure. Both positive and negative Weyl blocks are kept,
with the opposite-chirality Majorana operation determined rather
than imposed independently. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

lemma sg_pair_sq(i j:Fin 6)(hi:i≠5)(hj:j≠5)(h:i≠j):
 (sg i*sg j)*(sg i*sg j)= -1:=by
 rw [show (sg i*sg j)*(sg i*sg j)=sg i*(sg j*sg i)*sg j by noncomm_ring,
   sg_anti j i h.symm,mul_neg,neg_mul,show sg i*(sg i*sg j)*sg j=(sg i*sg i)*(sg j*sg j) by noncomm_ring,
   sg_sq i hi,sg_sq j hj,mul_one]
lemma YU_comm:Y*(U*V)=(U*V)*Y:=sg_pair_comm 1 2 3 (by decide) (by decide)
lemma XU_comm:X*(U*V)=(U*V)*X:=sg_pair_comm 0 2 3 (by decide) (by decide)
lemma XY_UV_comm:(X*Y)*(U*V)=(U*V)*(X*Y):=by
 rw [mul_assoc,YU_comm,←mul_assoc,XU_comm,mul_assoc]
theorem gwH_square:gwH*gwH=1:=by
 unfold gwH
 rw [show X*Y*U*V=(X*Y)*(U*V) by noncomm_ring,
   show ((X*Y)*(U*V))*((X*Y)*(U*V))=(X*Y)*((U*V)*(X*Y))*(U*V) by noncomm_ring,
   ←XY_UV_comm,show (X*Y)*(X*Y*(U*V))*(U*V)=((X*Y)*(X*Y))*((U*V)*(U*V)) by noncomm_ring,
   sg_pair_sq 0 1 (by decide) (by decide) (by decide),
   sg_pair_sq 2 3 (by decide) (by decide) (by decide),neg_mul,mul_neg,neg_neg,one_mul]

def gwSwap:M32:=X*D
lemma gwSwap_sq:gwSwap*gwSwap= -1:=sg_pair_sq 0 4 (by decide) (by decide) (by decide)
lemma gwSwap_anti:gwH*gwSwap= -(gwSwap*gwH):=by
 rw [gwSwap,←mul_assoc,HX_anti,neg_mul,mul_assoc,HD_comm,mul_assoc]
lemma gwH_real:realOperator gwH:=
 realOp_mul (realOp_mul (realOp_mul (sg_real 0) (sg_real 1)) (sg_real 2)) (sg_real 3)
lemma gwSwap_real:realOperator gwSwap:=realOp_mul (sg_real 0) (sg_real 4)

def gwH16:M16:=aK (ga 2*ga 3)*sK (τ 3*τ 4)
def gwSwap16:M16:=aK (ga 2*ga 1)
lemma gwH_blocks:gwH=fromBlocks gwH16 0 0 gwH16:=by
 change GA 2*GA 3*GS 3*GS 4=_
 rw [show GA 2*GA 3*GS 3*GS 4=(GA 2*GA 3)*(GS 3*GS 4) by noncomm_ring,GA,GA,GS,GS,aa,ss]
 simp [evenA,evenS,gwH16,Matrix.fromBlocks_multiply]
lemma gwSwap_blocks:gwSwap=fromBlocks gwSwap16 0 0 gwSwap16:=by
 change GA 2*GA 1=_
 rw [GA,GA,aa]
 rfl
lemma equalBlock_left(A:M16)(v:V16):fromBlocks A 0 0 A *ᵥ left v=left (A *ᵥ v):=by
 ext p;rcases p with p|p <;>simp [left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma equalBlock_right(A:M16)(v:V16):fromBlocks A 0 0 A *ᵥ right v=right (A *ᵥ v):=by
 ext p;rcases p with p|p <;>simp [right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma Hleft(v:V16):gwH *ᵥ left v=left (gwH16 *ᵥ v):=by rw [gwH_blocks,equalBlock_left]
lemma Hright(v:V16):gwH *ᵥ right v=right (gwH16 *ᵥ v):=by rw [gwH_blocks,equalBlock_right]
lemma Sleft(v:V16):gwSwap *ᵥ left v=left (gwSwap16 *ᵥ v):=by rw [gwSwap_blocks,equalBlock_left]
lemma H16_square(v:V16):gwH16 *ᵥ (gwH16 *ᵥ v)=v:=by
 apply left_inj_real
 rw [←Hleft,←Hleft,Matrix.mulVec_mulVec,gwH_square,Matrix.one_mulVec]
lemma S16_square(v:V16):gwSwap16 *ᵥ (gwSwap16 *ᵥ v)= -v:=by
 apply left_inj_real
 rw [←Sleft,←Sleft,Matrix.mulVec_mulVec,gwSwap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma H16_S16(v:V16):gwH16 *ᵥ (gwSwap16 *ᵥ v)= -(gwSwap16 *ᵥ (gwH16 *ᵥ v)):=by
 apply left_inj_real
 rw [←Hleft,←Sleft,Matrix.mulVec_mulVec,gwSwap_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,Hleft,Sleft,left_neg]
lemma H16_real(v:V16):majorana16 (gwH16 *ᵥ v)=gwH16 *ᵥ majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,←Hleft,gwH_real,majorana_left,Hleft]
lemma S16_real(v:V16):majorana16 (gwSwap16 *ᵥ v)=gwSwap16 *ᵥ majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,←Sleft,gwSwap_real,majorana_left,Sleft]
#print axioms gwH_blocks
#print axioms gwH_square
#print axioms H16_real
#print axioms S16_real
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
