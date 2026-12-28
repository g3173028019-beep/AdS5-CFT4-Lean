import AdS5CFT4.SUSY.DyonClifford

/-! Exact real Majorana–Weyl half supersymmetry count for the actual
dyonic projector; the previous generic RankWall real involution
half-count is reused, not another formal eight-state assumption.
No complex count is substituted for the physical sixteen real
Poincare supercharges of N=4 SYM. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Dyon
open RankWall

def evenOp(A:M32):Prop:=chirality*A=A*chirality
lemma evenPair(i j:Fin 6):evenOp (dg i*dg j):=by
 unfold evenOp
 rw [←mul_assoc,dg_chiral,neg_mul,mul_assoc,dg_chiral,mul_neg,neg_neg,←mul_assoc]
lemma evenMul{A B:M32}(hA:evenOp A)(hB:evenOp B):evenOp (A*B):=by
 unfold evenOp at *
 rw [←mul_assoc,hA,mul_assoc,hB,←mul_assoc]
lemma evenAdd{A B:M32}(hA:evenOp A)(hB:evenOp B):evenOp (A+B):=by
 unfold evenOp at *
 rw [mul_add,hA,hB,add_mul]
lemma evenSmul(z:ℂ){A:M32}(h:evenOp A):evenOp (z • A):=by
 unfold evenOp at *
 rw [mul_smul_comm,smul_mul_assoc,h]
lemma dyon_even(s c:ℝ):evenOp (dyonP s c):=by
 unfold dyonP electricP magneticP
 apply evenAdd (evenSmul _ (evenPair 4 0)) (evenSmul _ ?_)
 rw [show H*vol3=(H*X)*(Y*Z) by unfold vol3;noncomm_ring]
 exact evenMul (evenPair 4 1) (evenPair 2 3)
lemma swap_even:evenOp swapP:=evenPair 4 5

def leftBlock(A:M32):M16:=A.submatrix Sum.inl Sum.inl
lemma even_apply_left(A:M32)(h:evenOp A)(v:V16):A *ᵥ left v=left (leftBlock A *ᵥ v):=by
 have E:chirality *ᵥ left v=left v:=by
   ext p;rcases p with p|p <;>simp [left,chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
 have C:chirality *ᵥ (A *ᵥ left v)=A *ᵥ left v:=by
   rw [Matrix.mulVec_mulVec,h,←Matrix.mulVec_mulVec,E]
 rw [positive_chiral_left _ C]
 apply congrArg left
 ext p
 simp [leftBlock,Matrix.mulVec,dotProduct,left,Fintype.sum_sum_type,Matrix.submatrix_apply]
lemma even_real_left(A:M32)(h:evenOp A)(hr:realOperator A)(v:V16):
 majorana16 (leftBlock A *ᵥ v)=leftBlock A *ᵥ majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,←even_apply_left A h,hr,majorana_left,even_apply_left A h]

def dyonOp(s c:ℝ):MWfixed→ₗ[ℝ]MWfixed:=
 realLinear16 (leftBlock (dyonP s c)) (even_real_left _ (dyon_even s c) (dyon_real s c))
def dyonSwap:MWfixed→ₗ[ℝ]MWfixed:=
 realLinear16 (leftBlock swapP) (even_real_left _ swap_even swap_real)
lemma dyonOp_sq(s c:ℝ)(u:s^2+c^2=1)(v:MWfixed):dyonOp s c (dyonOp s c v)=v:=by
 apply Subtype.ext
 apply left_inj_real
 change left (leftBlock (dyonP s c) *ᵥ (leftBlock (dyonP s c) *ᵥ v.val))=left v.val
 rw [←even_apply_left _ (dyon_even s c),←even_apply_left _ (dyon_even s c),
   Matrix.mulVec_mulVec,dyon_sq s c u,Matrix.one_mulVec]
lemma dyonSwap_sq(v:MWfixed):dyonSwap (dyonSwap v)= -v:=by
 apply Subtype.ext
 apply left_inj_real
 change left (leftBlock swapP *ᵥ (leftBlock swapP *ᵥ v.val))=left (-v.val)
 rw [←even_apply_left _ swap_even,←even_apply_left _ swap_even,
   Matrix.mulVec_mulVec,swap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma dyonOpSwap(s c:ℝ)(v:MWfixed):dyonOp s c (dyonSwap v)= -dyonSwap (dyonOp s c v):=by
 apply Subtype.ext
 apply left_inj_real
 change left (leftBlock (dyonP s c) *ᵥ (leftBlock swapP *ᵥ v.val))=
  left (-(leftBlock swapP *ᵥ (leftBlock (dyonP s c) *ᵥ v.val)))
 rw [←even_apply_left _ (dyon_even s c),←even_apply_left _ swap_even,Matrix.mulVec_mulVec,
   dyon_swap_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,
   ←even_apply_left _ swap_even,←even_apply_left _ (dyon_even s c)]

abbrev preserved(s c:ℝ):=signSpace (dyonOp s c) 1
lemma selected_real_dimension(s c:ℝ)(u:s^2+c^2=1):Module.finrank ℝ (preserved s c)=8:=by
 have H:=half_dimension (dyonOp s c) dyonSwap (dyonOp_sq s c u) dyonSwap_sq (dyonOpSwap s c)
 have K:=LinearEquiv.finrank_eq (swapSigns (dyonOp s c) dyonSwap dyonSwap_sq (dyonOpSwap s c))
 rw [K,MWfixed_real_dim] at H
 change Module.finrank ℝ (preserved s c)+Module.finrank ℝ (preserved s c)=16 at H
 omega
lemma preserved_full(s c:ℝ)(v:MWfixed):v∈preserved s c↔dyonP s c *ᵥ left v.val=left v.val:=by
 rw [pos_mem,even_apply_left _ (dyon_even s c)]
 constructor
 · intro h
   have k:=congrArg Subtype.val h
   change leftBlock (dyonP s c) *ᵥ v.val=v.val at k
   exact congrArg left k
 · intro h
   apply Subtype.ext
   change leftBlock (dyonP s c) *ᵥ v.val=v.val
   exact left_inj_real h
#print axioms selected_real_dimension
#print axioms preserved_full
end AdS5CFT4.SUSY.IIBSpin.Dyon
