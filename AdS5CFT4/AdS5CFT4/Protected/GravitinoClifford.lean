import AdS5CFT4.SUSY.SchurIIBKillingRR
/-! Actual 5d Lorentz Clifford contractions for Rarita–Schwinger.
Use the verified IIB gamma factor with mostly plus signs, raising
and lowering the time index explicitly. Increasing distinct slots
are the antisymmetrized gamma products. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
abbrev I:=Fin 5
def metric(i j:I):ℂ:=if i=j then (η i:ℂ) else 0
def gamma2(a b:I):M:=if a=b then 0 else ga a*ga b
def gamma3(a b c:I):M:=if a=b∨a=c∨b=c then 0 else ga a*ga b*ga c
lemma ga_square(i:I):ga i*ga i=(η i:ℂ) • (1:M):=by
 have H:=ga_cliff i i
 rw [if_pos rfl] at H
 have K:(if i=0 then (-2:ℂ) else 2)=2*(η i:ℂ):=by unfold η;split_ifs <;>norm_num
 rw [K,mul_smul,two_smul] at H
 ext a b
 have E:=congrArg (fun A:M=>A a b) H
 simp [Matrix.add_apply] at E ⊢
 linear_combination E/2
lemma ga_anti(i j:I)(h:i≠j):ga i*ga j= -(ga j*ga i):=by
 have H:=ga_cliff i j;rw [if_neg h] at H;exact eq_neg_of_add_eq_zero_left H
lemma gamma2_expand(a b:I):gamma2 a b=ga a*ga b-(metric a b) • (1:M):=by
 unfold gamma2 metric
 by_cases H:a=b
 · subst b;rw [if_pos rfl,if_pos rfl,ga_square,sub_self]
 · simp [H]
lemma gamma3_expand(a b c:I):
 gamma3 a b c=ga a*ga b*ga c-metric a b • ga c+metric a c • ga b-metric b c • ga a:=by
 unfold gamma3 metric
 by_cases h:a=b
 · subst b
   by_cases e:a=c
   · subst c
     rw [ga_square,smul_mul_assoc,one_mul];simp
   · rw [ga_square,smul_mul_assoc,one_mul];simp [e]
 by_cases e:a=c
 · subst c
   rw [mul_assoc,ga_anti b a (Ne.symm h),mul_neg,←mul_assoc,ga_square,smul_mul_assoc,one_mul]
   simp [h,Ne.symm h]
 by_cases f:b=c
 · subst c
   rw [mul_assoc,ga_square,mul_smul_comm,mul_one]
   simp [h]
 simp [h,e,f]
lemma down_C(i:I):gLower i=(η i:ℂ) • ga i:=by rw [gLower,RCLike.real_smul_eq_coe_smul (K:=ℂ)];rfl
lemma up_down(i:I):ga i*gLower i=1:=by
 rw [down_C,mul_smul_comm,ga_square,smul_smul]
 have H:(η i:ℂ)*(η i:ℂ)=1:=by unfold η;split_ifs <;>norm_num
 rw [H,one_smul]
lemma down_up(i:I):gLower i*ga i=1:=by
 rw [down_C,smul_mul_assoc,ga_square,smul_smul]
 have H:(η i:ℂ)*(η i:ℂ)=1:=by unfold η;split_ifs <;>norm_num
 rw [H,one_smul]
lemma down_anti(i j:I)(h:i≠j):gLower i*ga j= -(ga j*gLower i):=by rw [down_C,smul_mul_assoc,mul_smul_comm,ga_anti i j h,smul_neg]
lemma ga_down_anti(i j:I)(h:i≠j):ga i*gLower j= -(gLower j*ga i):=by rw [down_C,mul_smul_comm,smul_mul_assoc,ga_anti i j h,smul_neg]
/-- Middle-index contraction accounts for the external −γ/(2L)
RR contribution. The −3 is from precisely the three remaining
directions in five dimensions. -/
lemma middle_contract_row(a b i:I)(h:a≠b):
 gamma3 a i b*gLower i=if i=a∨i=b then 0 else -gamma2 a b:=by
 by_cases p:i=a
 · subst i;simp [gamma3]
 by_cases q:i=b
 · subst i;simp [gamma3]
 rw [if_neg (show ¬(i=a∨i=b) by simp [p,q])]
 unfold gamma3 gamma2
 rw [if_neg (show ¬(a=i∨a=b∨i=b) by simp [Ne.symm p,h,q]),if_neg h]
 rw [mul_assoc (ga a*ga i),ga_down_anti b i (Ne.symm q)]
 calc _= -(ga a*(ga i*gLower i)*ga b):=by noncomm_ring
      _=_:=by rw [up_down,mul_one]
theorem middle_contract(a b:I):
 (∑i:I,gamma3 a i b*gLower i)=(-3:ℂ) • gamma2 a b:=by
 by_cases h:a=b
 · subst b;simp [gamma3,gamma2]
 simp_rw [middle_contract_row a b _ h]
 -- count is independent of the physical time direction; each
 -- surviving term has the same raised/lowered contraction.
 fin_cases a <;>fin_cases b <;>simp_all [Fin.sum_univ_five,h] <;>module
lemma tau_square(i:I):τ i*τ i=(1:M):=by
 have H:=tau_cliff i i
 rw [if_pos rfl,two_smul] at H
 ext a b
 have E:=congrArg (fun A:M=>A a b) H
 simp [Matrix.add_apply] at E ⊢
 linear_combination E/2
/-- Gamma contraction of a two-index antisymmetric matrix, and
the corresponding three-index contraction at the first index. -/
lemma first_two_row(a b:I):gLower a*gamma2 a b=if a=b then 0 else ga b:=by
 unfold gamma2
 by_cases h:a=b
 · simp [h]
 · rw [if_neg h,if_neg h,←mul_assoc,down_up,one_mul]
lemma first_three_row(a b c:I)(h:b≠c):
 gLower a*gamma3 a b c=if a=b∨a=c then 0 else gamma2 b c:=by
 by_cases p:a=b
 · subst a;simp [gamma3]
 by_cases q:a=c
 · subst a;simp [gamma3,h]
 unfold gamma3 gamma2
 rw [if_neg (show ¬(a=b∨a=c∨b=c) by simp [p,q,h]),if_neg (show ¬(a=b∨a=c) by simp [p,q]),if_neg h]
 calc _=(gLower a*ga a)*ga b*ga c:=by noncomm_ring
      _=_:=by rw [down_up,one_mul]
theorem first_two(b:I):(∑a:I,gLower a*gamma2 a b)=(4:ℂ) • ga b:=by
 simp_rw [first_two_row]
 fin_cases b <;>norm_num [Fin.sum_univ_five] <;>module
theorem first_three(b c:I):(∑a:I,gLower a*gamma3 a b c)=(3:ℂ) • gamma2 b c:=by
 by_cases h:b=c
 · subst c;simp [gamma3,gamma2]
 simp_rw [first_three_row _ b c h]
 fin_cases b <;>fin_cases c <;>simp_all [Fin.sum_univ_five,h] <;>module
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.gamma3_expand
#print axioms AdS5CFT4.Protected.Gravitino.middle_contract
#print axioms AdS5CFT4.Protected.Gravitino.first_two
#print axioms AdS5CFT4.Protected.Gravitino.first_three
