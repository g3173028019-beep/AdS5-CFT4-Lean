import AdS5CFT4.SUSY.WordQPermutation
/-! Algebra of the actual Koszul sign switch on two distinct
slots. The parity projectors satisfy true idempotence;
an odd map on one slot flips that slot's sign and picks up
the parity of the other slot. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

lemma site_odd_square{n:ℕ}(j:Fin n):site j oddProj*site j oddProj=site j oddProj:=by
 rw [site_comp_same,oddProj_square]
lemma site_parity_square{n:ℕ}(j:Fin n):site j parityOp*site j parityOp=1:=by
 rw [site_comp_same,parity_square,site_one]
lemma site_parity_proj{n:ℕ}(j:Fin n):site j parityOp=1-2*site j oddProj:=by
 rw [two_mul]
 have H:site j oddProj+site j oddProj=1-site j parityOp:=by
  rw [site_sub_proj,←add_smul]
  norm_num
 rw [H];abel
lemma site_odd_flip{n:ℕ}(j:Fin n)(A:Op)(odd:parityOp*A= -(A*parityOp)):
 site j oddProj*site j A=site j A*(1-site j oddProj):=by
 rw [site_comp_same,oddProj_odd A odd,←site_comp_same,site_sub,site_one]

theorem signSwitch_symm{n:ℕ}(p q:Fin n)(ne:p≠q):signSwitch p q=signSwitch q p:=by
 unfold signSwitch;rw [site_comm_distinct p q ne oddProj oddProj]

theorem signSwitch_flip_left{n:ℕ}(p q:Fin n)(ne:p≠q)(A:Op)(odd:parityOp*A= -(A*parityOp)):
 signSwitch p q*site p A=site p A*site q parityOp*signSwitch p q:=by
 let O:=site p oddProj
 let T:=site q oddProj
 let X:=site p A
 let P:=site q parityOp
 have OX:O*X=X*(1-O):=site_odd_flip p A odd
 have TX:T*X=X*T:=site_comm_distinct q p (Ne.symm ne) oddProj A
 have TO:T*O=O*T:=site_comm_distinct q p (Ne.symm ne) oddProj oddProj
 have TT:T*T=T:=site_odd_square q
 have E:P=1-2*T:=site_parity_proj q
 have J:P*(1-2*(O*T))=1-2*((1-O)*T):=by
  rw [E]
  have FOUR:(4:WOp n)=2+2:=by norm_num
  calc
   _=1-2*T-2*(O*T)+4*((T*O)*T):=by rw [FOUR];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
   _=1-2*T-2*(O*T)+4*(O*T):=by rw [TO,mul_assoc,TT]
   _=_:=by rw [FOUR];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
 change (1-2*(O*T))*X=X*P*(1-2*(O*T))
 calc
  _=X-2*O*(T*X):=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=X-2*(O*X)*T:=by rw [TX];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=X*(1-2*((1-O)*T)):=by rw [OX];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=_:=by rw [←J];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
theorem signSwitch_flip_right{n:ℕ}(p q:Fin n)(ne:p≠q)(A:Op)(odd:parityOp*A= -(A*parityOp)):
 signSwitch p q*site q A=site q A*site p parityOp*signSwitch p q:=by
 rw [signSwitch_symm p q ne];exact signSwitch_flip_left q p (Ne.symm ne) A odd
lemma signSwitch_comm_left_parity{n:ℕ}(p q:Fin n)(ne:p≠q):
 signSwitch p q*site p parityOp=site p parityOp*signSwitch p q:=by
 let O:=site p oddProj
 let T:=site q oddProj
 let P:=site p parityOp
 have TP:T*P=P*T:=site_comm_distinct q p (Ne.symm ne) oddProj parityOp
 have OP:O*P=P*O:=by
  dsimp [O,P];rw [site_comp_same,site_comp_same,oddProj_parity_comm]
 change (1-2*(O*T))*P=P*(1-2*(O*T))
 calc
  _=P-2*O*(T*P):=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=P-2*(O*P)*T:=by rw [TP];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=_:=by rw [OP];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel

lemma site_other_odd_comm{n:ℕ}(i j:Fin n)(ne:i≠j)(A B:Op)(hP:A*parityOp=parityOp*A):
 site i A*oddSite j B=oddSite j B*site i A:=by
 unfold site oddSite
 rw [←PiTensorProduct.map_mul,←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext k
 by_cases H:k=i
 · subst k;rw [siteFamily_here]
   rcases lt_or_gt_of_ne ne with h|h
   · simpa [oddFamily_before _ _ _ h] using hP
   · simp [oddFamily_after _ _ _ h]
 · rw [siteFamily_else _ _ _ H,one_mul,mul_one]
lemma signSwitch_comm_outside{n:ℕ}(p q i:Fin n)(nep:p≠i)(neq:q≠i)(A:Op):
 signSwitch p q*oddSite i A=oddSite i A*signSwitch p q:=by
 let O:=site p oddProj
 let T:=site q oddProj
 let X:=oddSite i A
 have OX:O*X=X*O:=site_other_odd_comm p i nep oddProj A oddProj_parity_comm
 have TX:T*X=X*T:=site_other_odd_comm q i neq oddProj A oddProj_parity_comm
 change (1-2*(O*T))*X=X*(1-2*(O*T))
 calc
  _=X-2*O*(T*X):=by simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=X-2*(O*X)*T:=by rw [TX];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=_:=by rw [OX];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
#print axioms signSwitch_flip_left
#print axioms signSwitch_flip_right
#print axioms signSwitch_comm_left_parity
#print axioms signSwitch_comm_outside
end AdS5CFT4.SUSY.Singleton.IndexDifferential
