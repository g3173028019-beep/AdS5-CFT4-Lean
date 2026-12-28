import AdS5CFT4.Protected.FourBPSLorentzScalar
/-! True local SU(4) raising action on all Q and barQ labels
in the same physical singleton, using the independently proved
graded oscillator gl(4|4) bracket. No use of a tabulated
irreducible character to impose highest weights. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false

private lemma op_zero_sub(A:Op):(0:Op)-A=-A:=by
 apply LinearMap.ext;intro v;simp only [LinearMap.sub_apply,LinearMap.zero_apply,LinearMap.neg_apply,zero_sub]
private lemma op_sub_zero(A:Op):A-(0:Op)=A:=by
 apply LinearMap.ext;intro v;simp only [LinearMap.sub_apply,LinearMap.zero_apply,sub_zero]
private lemma op_sub_neg(A B:Op):A- -B=A+B:=by
 apply LinearMap.ext;intro v;simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.add_apply,sub_neg_eq_add]
private lemma op_neg_zero: -(0:Op)=0:=by
 apply LinearMap.ext;intro v;simp only [LinearMap.neg_apply,LinearMap.zero_apply,neg_zero]
private lemma op_neg_neg(A:Op): - -A=A:=by
 apply LinearMap.ext;intro v;simp only [LinearMap.neg_apply,neg_neg]

lemma Q_read_E(i:Fin 2)(a:Fin 4):Q i a=E (aIdx i) (cIdx a):=rfl
lemma Qbar_read_E(i:Fin 2)(a:Fin 4):Qbar i a= -E (cIdx a) (bIdx i):=by
 unfold E U V data Canonical.CanonicalData.up Canonical.CanonicalData.down
 change bCreate (.inr i)*fCreate a= -(fCreate a* -bCreate (.inr i))
 rw [bos_ferm_C_C]
 apply LinearMap.ext;intro v
 simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]
lemma R_offdiag(a b:Fin 4)(h:a≠b):R a b=E (cIdx a) (cIdx b):=by
 unfold R
 rw [if_neg h,E_c]
 apply LinearMap.ext;intro v
 simp only [LinearMap.sub_apply,LinearMap.zero_apply,sub_zero]

theorem actual_R_Q(a b c:Fin 4)(i:Fin 2)(h:a≠b):
 R a b*Q i c-Q i c*R a b= -(if c=a then Q i b else 0):=by
 rw [R_offdiag _ _ h,Q_read_E]
 have H:=gl_bracket (cIdx a) (cIdx b) (aIdx i) (cIdx c)
 simpa [op_zero_sub,op_sub_zero,op_sub_neg,op_neg_zero,AdS5CFT4.SUSY.Singleton.xor,signed,Canonical.signed,Canonical.odd,Canonical.aIdx,Canonical.cIdx,Q_read_E] using H

theorem actual_R_Qbar(a b c:Fin 4)(i:Fin 2)(h:a≠b):
 R a b*Qbar i c-Qbar i c*R a b=if b=c then Qbar i a else 0:=by
 rw [R_offdiag _ _ h,Qbar_read_E,Qbar_read_E]
 have H:=gl_bracket (cIdx a) (cIdx b) (cIdx c) (bIdx i)
 have J:E (cIdx a) (cIdx b)*E (cIdx c) (bIdx i)-E (cIdx c) (bIdx i)*E (cIdx a) (cIdx b)=
   if b=c then E (cIdx a) (bIdx i) else 0:=by
   simpa [op_zero_sub,op_sub_zero,op_sub_neg,op_neg_zero,AdS5CFT4.SUSY.Singleton.xor,signed,Canonical.signed,Canonical.odd,Canonical.bIdx,Canonical.cIdx] using H
 have K:E (cIdx a) (cIdx b)* -E (cIdx c) (bIdx i)- -E (cIdx c) (bIdx i)*E (cIdx a) (cIdx b)=
   -(E (cIdx a) (cIdx b)*E (cIdx c) (bIdx i)-E (cIdx c) (bIdx i)*E (cIdx a) (cIdx b)):=by
    apply LinearMap.ext;intro v
    simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,map_sub,map_neg]
    abel
 rw [K,J]
 split_ifs <;>simp only [op_neg_neg,op_neg_zero] <;>try rfl

lemma R_even(a b:Fin 4)(h:a≠b):R a b*parityOp=parityOp*R a b:=by
 rw [R_offdiag a b h,E_c]
 symm
 rw [←mul_assoc,parity_fCreate]
 have A:-(fCreate a*parityOp)*fAnnih b= -(fCreate a*(parityOp*fAnnih b)):=by
   apply LinearMap.ext;intro v;simp only [Module.End.mul_apply,LinearMap.neg_apply]
 rw [A,parity_fAnnih]
 apply LinearMap.ext;intro v
 simp only [Module.End.mul_apply,map_neg,LinearMap.neg_apply,neg_neg]

lemma all_Q_odd(i:Fin 2)(a:Fin 4):parityOp*Q i a= -(Q i a*parityOp):=by
 unfold Q
 rw [←mul_assoc,parity_bCreate,mul_assoc,parity_fAnnih]
 apply LinearMap.ext;intro v
 simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]
lemma all_Qbar_odd(i:Fin 2)(a:Fin 4):parityOp*Qbar i a= -(Qbar i a*parityOp):=by
 unfold Qbar
 rw [←mul_assoc,parity_bCreate,mul_assoc,parity_fCreate]
 apply LinearMap.ext;intro v
 simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]

theorem actual_QQbar(i j:Fin 2)(a b:Fin 4):
 Q i a*Qbar j b+Qbar j b*Q i a=if a=b then P i j else 0:=by
 have H:=gl_bracket (aIdx i) (cIdx a) (cIdx b) (bIdx j)
 have J:E (aIdx i) (cIdx a)*E (cIdx b) (bIdx j)+E (cIdx b) (bIdx j)*E (aIdx i) (cIdx a)=
     if a=b then E (aIdx i) (bIdx j) else 0:=by
   simpa [op_zero_sub,op_sub_zero,op_sub_neg,op_neg_zero,AdS5CFT4.SUSY.Singleton.xor,signed,Canonical.signed,Canonical.odd,Canonical.aIdx,Canonical.bIdx,Canonical.cIdx,sub_neg_eq_add] using H
 rw [Q_read_E,Qbar_read_E]
 have K:E (aIdx i) (cIdx a)* -E (cIdx b) (bIdx j)+ -E (cIdx b) (bIdx j)*E (aIdx i) (cIdx a)=
     -(E (aIdx i) (cIdx a)*E (cIdx b) (bIdx j)+E (cIdx b) (bIdx j)*E (aIdx i) (cIdx a)):=by
   apply LinearMap.ext;intro v
   simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.neg_apply,map_neg]
   abel
 rw [K,J]
 have E1:E (aIdx i) (bIdx j)= -P i j:=by
   change bCreate (.inl i)* -bCreate (.inr j)= -(bCreate (.inl i)*bCreate (.inr j))
   apply LinearMap.ext;intro v
   simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]
 rw [E1]
 split_ifs <;>simp only [op_neg_neg,op_neg_zero] <;>try rfl

#print axioms actual_R_Q
#print axioms actual_R_Qbar
#print axioms actual_QQbar
end AdS5CFT4.Protected.FourBPS
