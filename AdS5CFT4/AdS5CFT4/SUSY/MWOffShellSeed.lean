import AdS5CFT4.SUSY.MWGauginoClosure
import AdS5CFT4.SUSY.MWFierzTables
/-! Concrete real positive-chiral MW seed and independent first
jet chosen in the actual Lorentz Clifford frame. Both are literally
two-coordinate spinors, not arbitrary complex states. Their
Majorana fixed property is checked using the actual B matrix
factorization and its measured four-dimensional matrix actions. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWOffShell
open IIBSpin MWFierz SchurKK ClassicalSYM
def u0:V4:=Pi.single (Sum.inl (0:Fin 2)) 1
def u1:V4:=Pi.single (Sum.inl (1:Fin 2)) 1
def p00:S16:=(.inl 0,.inl 0)
def p11:S16:=(.inl 1,.inl 1)
def p01:S16:=(.inl 0,.inl 1)
def p10:S16:=(.inl 1,.inl 0)
def e16:V16:=tens u0 u0+tens u1 u1
def d16:V16:=tens u0 u1-tens u1 u0
def e:V32:=left e16
def d:V32:=left d16
lemma eps_pos:chirality *ᵥ e=e:=by
 ext p;rcases p with p|p <;>simp [e,chirality,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
lemma jet_pos:chirality *ᵥ d=d:=by
 ext p;rcases p with p|p <;>simp [d,chirality,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
lemma u0_ga:ga 0*ᵥ u0=(-Complex.I) • u0:=by
 unfold ga scaleA
 simp only [if_pos rfl,Matrix.smul_mulVec]
 congr 1
 ext p;rcases p with p|p <;>fin_cases p <;>norm_num [Γ,radial,u0,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Pi.single_apply]
lemma u1_ga:ga 0*ᵥ u1=(-Complex.I) • u1:=by
 unfold ga scaleA
 simp only [if_pos rfl,Matrix.smul_mulVec]
 congr 1
 ext p;rcases p with p|p <;>fin_cases p <;>norm_num [Γ,radial,u1,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Pi.single_apply]
lemma JS_u0:JS*ᵥ u0=u1:=by
 ext p
 simp only [u0,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JS_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJS,MWFierz.code,ev,u1,Pi.single_apply]
lemma JS_u1:JS*ᵥ u1= -u0:=by
 ext p
 simp only [u1,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JS_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJS,MWFierz.code,ev,u0,Pi.single_apply]
lemma JA_u0:JA*ᵥ u0= -u1:=by
 ext p
 simp only [u0,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JA_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJA,MWFierz.code,ev,u1,Pi.single_apply]
lemma JA_u1:JA*ᵥ u1=u0:=by
 ext p
 simp only [u1,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JA_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJA,MWFierz.code,ev,u0,Pi.single_apply]
lemma ap_u0:(ga 0*ga 2*ga 4)*ᵥ u0=Complex.I • u1:=by
 rw [mul_assoc,←JA,←Matrix.mulVec_mulVec,JA_u0,Matrix.mulVec_neg,u1_ga,neg_smul,neg_neg]
lemma ap_u1:(ga 0*ga 2*ga 4)*ᵥ u1=(-Complex.I) • u0:=by
 rw [mul_assoc,←JA,←Matrix.mulVec_mulVec,JA_u1,u0_ga]
lemma tens_linear(z:ℂ)(u v:V4):tens u (z • v)=z • tens u v:=by
 ext p;simp [tens,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm]
lemma tens_negL(u v:V4):tens (-u) v= -tens u v:=by ext p;simp [tens]
lemma B_tens(u v:V4):bLeft*ᵥ tens u v=(-Complex.I) • tens (JS*ᵥ u) ((ga 0*ga 2*ga 4)*ᵥ v):=by
 rw [bLeft_factor,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,aK_tensor,sK_tensor]
lemma e_conj:conjV e16=e16:=by
 ext p;rcases p with ⟨a,b⟩
 simp [conjV,e16,tens,u0,u1,Pi.single_apply]
lemma d_conj:conjV d16=d16:=by
 ext p;rcases p with ⟨a,b⟩
 simp [conjV,d16,tens,u0,u1,Pi.single_apply]
theorem real_e:majoranaC e=e:=by
 rw [e,majorana_left,majorana16_block,e_conj,e16,Matrix.mulVec_add,B_tens,B_tens,JS_u0,JS_u1,ap_u0,ap_u1,tens_negL,tens_linear,tens_linear]
 simp only [smul_neg,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,mul_neg]
 congr 1
 ext p
 simp [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,add_comm,sub_eq_add_neg]
theorem real_d:majoranaC d=d:=by
 rw [d,majorana_left,majorana16_block,d_conj,d16,Matrix.mulVec_sub,B_tens,B_tens,JS_u0,JS_u1,ap_u1,ap_u0,tens_negL,tens_linear,tens_linear]
 simp only [smul_neg,smul_smul,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
 congr 1
 ext p
 simp [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,add_comm,sub_eq_add_neg]
lemma e_read:e=Pi.single (Sum.inl p00) 1+Pi.single (Sum.inl p11) 1:=by
 ext p;rcases p with ⟨a,b⟩|⟨a,b⟩ <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [e,e16,p00,p11,left,tens,u0,u1,Pi.single_apply]
lemma d_read:d=Pi.single (Sum.inl p01) 1-Pi.single (Sum.inl p10) 1:=by
 ext p;rcases p with ⟨a,b⟩|⟨a,b⟩ <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [d,d16,p01,p10,left,tens,u0,u1,Pi.single_apply]
lemma d_nonzero:d≠0:=by
 intro H
 have E:=congrFun H (Sum.inl p01)
 norm_num [d_read,p01,p10,Pi.single_apply] at E
#print axioms real_e
#print axioms real_d
#print axioms d_nonzero
end AdS5CFT4.SUSY.MWOffShell
