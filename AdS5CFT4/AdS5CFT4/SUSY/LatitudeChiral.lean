import AdS5CFT4.SUSY.LatitudeGraph
/-! Keep the physical positive Poincare and negative conformal
Weyl seed. The latitude graph is odd and therefore has the
correct chirality. The four-gamma H and the two-gamma exchange
S are genuine even operators on the true 16-component space. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

lemma even_pair(i j:Fin 5):chirality*(lg i*lg j)=(lg i*lg j)*chirality:=by
 rw [←mul_assoc,lg_chiral,neg_mul,mul_assoc,lg_chiral,mul_neg,neg_neg,mul_assoc]
lemma H_even:chirality*H=H*chirality:=by
 unfold H
 rw [show P*Q*A*B=(P*Q)*(A*B) by noncomm_ring,←mul_assoc,even_pair,mul_assoc,even_pair,mul_assoc]
 noncomm_ring
lemma D0_odd(s:ℝ):chirality*D0 s= -(D0 s*chirality):=by
 rw [D0,mul_add,mul_smul_comm,mul_smul_comm,lg_chiral,lg_chiral,smul_neg,smul_neg,←neg_add,
  add_mul,smul_mul_assoc,smul_mul_assoc]
theorem graph_odd(s c:ℝ):chirality*graph s c= -(graph s c*chirality):=by
 rw [graph,mul_smul_comm,smul_mul_assoc,←mul_assoc,even_pair,mul_assoc,D0_odd,mul_neg,smul_neg]
 rw [←mul_assoc (lg 0*lg 4) (D0 s) chirality]
lemma C_pair_comm(i j:Fin 5)(hi:i≠4)(hj:j≠4):C*(lg i*lg j)=(lg i*lg j)*C:=by
 rw [←mul_assoc,lg_anti 4 i (Ne.symm hi),neg_mul,mul_assoc,lg_anti 4 j (Ne.symm hj),mul_neg,neg_neg,mul_assoc]
lemma C_H:C*H=H*C:=by
 unfold H
 rw [show P*Q*A*B=(P*Q)*(A*B) by noncomm_ring,←mul_assoc,C_pair_comm 0 1 (by decide) (by decide),
  mul_assoc,C_pair_comm 2 3 (by decide) (by decide),mul_assoc]
 noncomm_ring
lemma HB_anti:H*B= -(B*H):=by
 rw [B_H,H, mul_assoc,lg_sq 3,mul_one,lg_anti 0 1 (by decide),neg_mul]
def swap:M32:=B*C
lemma swap_even:chirality*swap=swap*chirality:=even_pair 3 4
lemma swap_sq:swap*swap= -(1:M32):=by
 unfold swap
 rw [show (B*C)*(B*C)=B*(C*B)*C by noncomm_ring,lg_anti 4 3 (by decide),mul_neg,neg_mul,
  show B*(B*C)*C=(B*B)*(C*C) by noncomm_ring,lg_sq 3,lg_sq 4,mul_one]
lemma H_swap:H*swap= -(swap*H):=by
 rw [swap,←mul_assoc,HB_anti,neg_mul,mul_assoc,←C_H,mul_assoc]

lemma chirality_left(v:V16):chirality *ᵥ left v=left v:=by
 ext p;rcases p with p|p <;>simp [chirality,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
lemma chirality_right(v:V16):chirality *ᵥ right v= -right v:=by
 ext p;rcases p with p|p <;>simp [chirality,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
lemma negative_chiral_right(v:V32)(h:chirality *ᵥ v= -v):
 v=right (fun p=>v (Sum.inr p)):=by
 ext p;rcases p with p|p
 · have E:=congrFun h (Sum.inl p)
   simp [chirality,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply] at E ⊢
   linear_combination E/2
 · rfl
lemma right_inj:Function.Injective right:=by
 intro u v H
 ext p
 exact congrFun H (Sum.inr p)

def evenBlock(M:M32):M16:=M.submatrix Sum.inl Sum.inl
def oddBlock(M:M32):M16:=M.submatrix Sum.inr Sum.inl
lemma even_action(M:M32)(h:chirality*M=M*chirality)(v:V16):
 M *ᵥ left v=left (evenBlock M *ᵥ v):=by
 have E:chirality *ᵥ (M *ᵥ left v)=M *ᵥ left v:=by
  rw [Matrix.mulVec_mulVec,h,←Matrix.mulVec_mulVec,chirality_left]
 rw [positive_chiral_left _ E]
 apply congrArg left
 ext p
 simp [evenBlock,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,left,Matrix.submatrix_apply]
lemma odd_action(M:M32)(h:chirality*M= -(M*chirality))(v:V16):
 M *ᵥ left v=right (oddBlock M *ᵥ v):=by
 have E:chirality *ᵥ (M *ᵥ left v)= -(M *ᵥ left v):=by
  rw [Matrix.mulVec_mulVec,h,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,chirality_left]
 rw [negative_chiral_right _ E]
 apply congrArg right
 ext p
 simp [oddBlock,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,left,Matrix.submatrix_apply]

def H16:M16:=evenBlock H
def S16lat:M16:=evenBlock swap
def G16(s c:ℝ):M16:=oddBlock (graph s c)
theorem H16_twice(v:V16):H16 *ᵥ (H16 *ᵥ v)=v:=by
 apply left_inj_real
 unfold H16
 rw [←even_action _ H_even,←even_action _ H_even,Matrix.mulVec_mulVec,H_sq,Matrix.one_mulVec]
theorem S16_twice(v:V16):S16lat *ᵥ (S16lat *ᵥ v)= -v:=by
 apply left_inj_real
 unfold S16lat
 rw [←even_action _ swap_even,←even_action _ swap_even,Matrix.mulVec_mulVec,swap_sq,Matrix.neg_mulVec,
  Matrix.one_mulVec,left_neg]
theorem H16_S16(v:V16):H16 *ᵥ (S16lat *ᵥ v)= -(S16lat *ᵥ (H16 *ᵥ v)):=by
 apply left_inj_real
 unfold H16 S16lat
 rw [←even_action _ H_even,←even_action _ swap_even,Matrix.mulVec_mulVec,H_swap,Matrix.neg_mulVec,
  ←Matrix.mulVec_mulVec,even_action _ H_even,even_action _ swap_even,left_neg]

theorem chiral_latitude(s c:ℝ)(hs:s^2+c^2=1)(hc:c≠0)(u v:V16):
 latCondition s c (left u) (right v)↔v=G16 s c *ᵥ u ∧ (s=0 ∨ H16 *ᵥ u=u):=by
 rw [graph_condition s c hs hc,odd_action _ (graph_odd s c),even_action _ H_even]
 exact ⟨fun ⟨E,J⟩=>⟨right_inj E,J.imp_right (fun h=>left_inj_real h)⟩,
         fun ⟨E,J⟩=>⟨congrArg right E,J.imp_right (congrArg left)⟩⟩
#print axioms graph_odd
#print axioms H16_twice
#print axioms S16_twice
#print axioms H16_S16
#print axioms chiral_latitude
end AdS5CFT4.SUSY.IIBSpin.Latitude
