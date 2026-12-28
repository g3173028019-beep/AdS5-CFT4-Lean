import AdS5CFT4.Protected.FourBPSRBracket
/-! Original arbitrary-label supercharges and translations on
the actual four-singleton word, with their exact brackets.
The mixed bracket is exactly the physical translation, so
it vanishes in the conformal-primary quotient rather than
in the original Fock space. -/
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

lemma odd_site_neg{n:ℕ}(j:Fin n)(A:Op):oddSite j (-A)= -oddSite j A:=by
 rw [←op_zero_sub,odd_site_sub,odd_site_zero]
 apply LinearMap.ext;intro v;simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.zero_apply,zero_sub]
lemma wordOdd_neg(n:ℕ)(A:Op):wordOdd n (-A)= -wordOdd n A:=by
 unfold wordOdd
 simp_rw [odd_site_neg,sum_neg_distrib]

def LQ(i:Fin 2)(a:Fin 4):WOp 4:=wordOdd 4 (Q i a)
def BQ(i:Fin 2)(a:Fin 4):WOp 4:=wordOdd 4 (Qbar i a)
def TR(i j:Fin 2):WOp 4:=wordEven 4 (P i j)
def WR(a b:Fin 4):WOp 4:=wordEven 4 (R a b)

lemma local_QQ(i j:Fin 2)(a b:Fin 4):Q i a*Q j b+Q j b*Q i a=0:=by
 have H:=gl_bracket (aIdx i) (cIdx a) (aIdx j) (cIdx b)
 simpa [Q_read_E,AdS5CFT4.SUSY.Singleton.xor,Canonical.signed,Canonical.odd,
  Canonical.aIdx,Canonical.cIdx,op_sub_neg,op_neg_zero,op_sub_zero] using H
lemma local_BB(i j:Fin 2)(a b:Fin 4):Qbar i a*Qbar j b+Qbar j b*Qbar i a=0:=by
 have H:=gl_bracket (cIdx a) (bIdx i) (cIdx b) (bIdx j)
 have J:E (cIdx a) (bIdx i)*E (cIdx b) (bIdx j)+E (cIdx b) (bIdx j)*E (cIdx a) (bIdx i)=0:=by
   simpa [AdS5CFT4.SUSY.Singleton.xor,Canonical.signed,Canonical.odd,Canonical.bIdx,Canonical.cIdx,
     op_sub_neg,op_neg_zero,op_sub_zero] using H
 rw [Qbar_read_E,Qbar_read_E]
 apply LinearMap.ext;intro v
 have S:=congrArg (fun A:Op=>A v) J
 simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.neg_apply,map_neg,neg_neg,LinearMap.zero_apply] at S ⊢
 exact S

theorem actual_LL(i j:Fin 2)(a b:Fin 4):LQ i a*LQ j b+LQ j b*LQ i a=0:=by
 unfold LQ
 rw [word_odd_anti 4 _ _ (all_Q_odd i a) (all_Q_odd j b),local_QQ]
 simp [wordEven,site_zero]
theorem actual_BB(i j:Fin 2)(a b:Fin 4):BQ i a*BQ j b+BQ j b*BQ i a=0:=by
 unfold BQ
 rw [word_odd_anti 4 _ _ (all_Qbar_odd i a) (all_Qbar_odd j b),local_BB]
 simp [wordEven,site_zero]
theorem actual_LB(i j:Fin 2)(a b:Fin 4):LQ i a*BQ j b+BQ j b*LQ i a=if a=b then TR i j else 0:=by
 unfold LQ BQ TR
 rw [word_odd_anti 4 _ _ (all_Q_odd i a) (all_Qbar_odd j b),actual_QQbar]
 split_ifs <;>simp [wordEven,site_zero]

theorem word_R_left(a b c:Fin 4)(i:Fin 2)(h:a≠b):
 WR a b*LQ i c-LQ i c*WR a b= -(if c=a then LQ i b else 0):=by
 unfold WR LQ
 rw [word_even_odd_bracket 4 _ _ (R_even a b h),actual_R_Q a b c i h,wordOdd_neg]
 split_ifs <;>simp [wordOdd_zero]
theorem word_R_bar(a b c:Fin 4)(i:Fin 2)(h:a≠b):
 WR a b*BQ i c-BQ i c*WR a b=if b=c then BQ i a else 0:=by
 unfold WR BQ
 rw [word_even_odd_bracket 4 _ _ (R_even a b h),actual_R_Qbar a b c i h]
 split_ifs <;>simp [wordOdd_zero]

lemma P_read_E(i j:Fin 2):P i j= -E (aIdx i) (bIdx j):=by
 change bCreate (.inl i)*bCreate (.inr j)= -(bCreate (.inl i)* -bCreate (.inr j))
 apply LinearMap.ext;intro v
 simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]
lemma P_even(i j:Fin 2):P i j*parityOp=parityOp*P i j:=by
 unfold P
 rw [mul_assoc,←parity_bCreate,←mul_assoc,←parity_bCreate,mul_assoc]
lemma P_comm_Q(i j s:Fin 2)(a:Fin 4):P i j*Q s a-Q s a*P i j=0:=by
 have H:=gl_bracket (aIdx i) (bIdx j) (aIdx s) (cIdx a)
 have J:E (aIdx i) (bIdx j)*E (aIdx s) (cIdx a)-E (aIdx s) (cIdx a)*E (aIdx i) (bIdx j)=0:=by
   simpa [AdS5CFT4.SUSY.Singleton.xor,Canonical.signed,Canonical.odd,Canonical.aIdx,Canonical.bIdx,Canonical.cIdx,
     op_sub_zero] using H
 rw [P_read_E,Q_read_E]
 apply LinearMap.ext;intro v
 have S:=congrArg (fun A:Op=>A v) J
 simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,map_neg,LinearMap.zero_apply] at S ⊢
 rw [sub_eq_zero.mp S,sub_self]
lemma P_comm_Qbar(i j s:Fin 2)(a:Fin 4):P i j*Qbar s a-Qbar s a*P i j=0:=by
 have H:=gl_bracket (aIdx i) (bIdx j) (cIdx a) (bIdx s)
 have J:E (aIdx i) (bIdx j)*E (cIdx a) (bIdx s)-E (cIdx a) (bIdx s)*E (aIdx i) (bIdx j)=0:=by
   simpa [AdS5CFT4.SUSY.Singleton.xor,Canonical.signed,Canonical.odd,Canonical.aIdx,Canonical.bIdx,Canonical.cIdx,
     op_sub_zero] using H
 rw [P_read_E,Qbar_read_E]
 apply LinearMap.ext;intro v
 have S:=congrArg (fun A:Op=>A v) J
 simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,map_neg,neg_neg,LinearMap.zero_apply] at S ⊢
 exact S

theorem word_TR_left(i j s:Fin 2)(a:Fin 4):TR i j*LQ s a=LQ s a*TR i j:=by
 have E:=word_even_odd_bracket 4 (P i j) (Q s a) (P_even i j)
 rw [P_comm_Q,wordOdd_zero] at E
 exact sub_eq_zero.mp E
theorem word_TR_bar(i j s:Fin 2)(a:Fin 4):TR i j*BQ s a=BQ s a*TR i j:=by
 have E:=word_even_odd_bracket 4 (P i j) (Qbar s a) (P_even i j)
 rw [P_comm_Qbar,wordOdd_zero] at E
 exact sub_eq_zero.mp E

#print axioms actual_LL
#print axioms actual_BB
#print axioms actual_LB
#print axioms word_R_left
#print axioms word_R_bar
#print axioms word_TR_left
#print axioms word_TR_bar
end AdS5CFT4.Protected.FourBPS
