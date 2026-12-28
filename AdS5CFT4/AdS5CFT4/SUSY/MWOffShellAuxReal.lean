import AdS5CFT4.SUSY.MWOffShellAuxTable
/-! The eight sparse auxiliary candidates are actual real MW
spinors of the original Clifford frame, not merely complex
solutions of the bilinear equations. Verify the real structure
on the four underlying sparse coordinate pairs. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWOffShell
open IIBSpin MWFierz SchurKK ClassicalSYM
def u2:V4:=Pi.single (Sum.inr (0:Fin 2)) 1
def u3:V4:=Pi.single (Sum.inr (1:Fin 2)) 1
lemma u2_ga:ga 0*ᵥ u2=Complex.I • u2:=by
 ext p;rcases p with p|p <;>fin_cases p <;>
 norm_num [ga,scaleA,Γ,radial,u2,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Pi.single_apply,Matrix.smul_apply,smul_eq_mul]
lemma u3_ga:ga 0*ᵥ u3=Complex.I • u3:=by
 ext p;rcases p with p|p <;>fin_cases p <;>
 norm_num [ga,scaleA,Γ,radial,u3,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Pi.single_apply,Matrix.smul_apply,smul_eq_mul]
lemma JS_u2:JS*ᵥ u2=u3:=by
 ext p
 simp only [u2,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JS_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJS,MWFierz.code,ev,u3,Pi.single_apply]
lemma JS_u3:JS*ᵥ u3= -u2:=by
 ext p
 simp only [u3,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JS_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJS,MWFierz.code,ev,u2,Pi.single_apply]
lemma JA_u2:JA*ᵥ u2=u3:=by
 ext p
 simp only [u2,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JA_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJA,MWFierz.code,ev,u3,Pi.single_apply]
lemma JA_u3:JA*ᵥ u3= -u2:=by
 ext p
 simp only [u3,Matrix.mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
 rw [JA_read]
 rcases p with p|p <;>fin_cases p <;>norm_num [tabJA,MWFierz.code,ev,u2,Pi.single_apply]
lemma ap_u2:(ga 0*ga 2*ga 4)*ᵥ u2=Complex.I • u3:=by
 rw [mul_assoc,←JA,←Matrix.mulVec_mulVec,JA_u2,u3_ga]
lemma ap_u3:(ga 0*ga 2*ga 4)*ᵥ u3=(-Complex.I) • u2:=by
 rw [mul_assoc,←JA,←Matrix.mulVec_mulVec,JA_u3,Matrix.mulVec_neg,u2_ga,neg_smul]
lemma left_single(p:S16):left (Pi.single p 1)=auxBasis p:=by
 ext i;rcases i with i|i <;>simp [left,auxBasis,Pi.single_apply]
lemma tens_single(a b:Spin):tens (Pi.single a 1) (Pi.single b 1)=Pi.single (a,b) 1:=by
 ext p;rcases p with ⟨i,j⟩
 by_cases h:i=a <;>by_cases k:j=b <;>simp [tens,Pi.single_apply,h,k,Prod.mk.injEq]
lemma first_pair(k:Fin 4):Pi.single (auxFirst k) (1:ℂ)=
 (![tens u0 u0,tens u0 u1,tens u2 u2,tens u2 u3]:Fin 4→V16) k:=by
 fin_cases k <;>simp [auxFirst,p00,p01,u0,u1,u2,u3,tens_single]
lemma second_pair(k:Fin 4):Pi.single (auxSecond k) (1:ℂ)=
 (![tens u1 u1,tens u1 u0,tens u3 u3,tens u3 u2]:Fin 4→V16) k:=by
 fin_cases k <;>simp [auxSecond,p11,p10,u0,u1,u2,u3,tens_single]
lemma conj_single(p:S16):conjV (Pi.single p 1)=Pi.single p 1:=by
 ext i;by_cases h:i=p <;>simp [conjV,Pi.single_apply,h]
theorem real_basis_action(k:Fin 4):
 majoranaC (auxBasis (auxFirst k))=(auxSign k:ℂ) • auxBasis (auxSecond k):=by
 rw [←left_single,majorana_left,majorana16_block,conj_single,first_pair,←left_single,second_pair,←left_smul]
 apply congrArg left
 fin_cases k <;>norm_num [auxSign]
 · rw [B_tens,JS_u0,ap_u0,tens_linear,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
 · rw [B_tens,JS_u0,ap_u1,tens_linear,smul_smul]
   norm_num [Complex.I_mul_I,neg_mul,mul_neg,neg_one_smul]
 · rw [B_tens,JS_u2,ap_u2,tens_linear,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
 · rw [B_tens,JS_u2,ap_u3,tens_linear,smul_smul]
   norm_num [Complex.I_mul_I,neg_mul,mul_neg,neg_one_smul]
lemma reverse_basis_action(k:Fin 4):
 majoranaC (auxBasis (auxSecond k))=(auxSign k:ℂ) • auxBasis (auxFirst k):=by
 have H:=congrArg majoranaC (real_basis_action k)
 rw [majoranaC_twice,majoranaC_smul,show star (auxSign k:ℂ)=(auxSign k:ℂ) by simp] at H
 have K:(auxSign k:ℂ)*(auxSign k:ℂ)=1:=by fin_cases k <;>norm_num [auxSign]
 calc
  _=((auxSign k:ℂ)*(auxSign k:ℂ)) • majoranaC (auxBasis (auxSecond k)):=by rw [K,one_smul]
  _=(auxSign k:ℂ) • auxBasis (auxFirst k):=by rw [←smul_smul,←H]
theorem actual_aux_real(k:Fin 4)(b:Bool):majoranaC (aux k b)=aux k b:=by
 unfold aux
 rw [majoranaC_add,majoranaC_smul,majoranaC_smul,real_basis_action,reverse_basis_action,smul_smul,smul_smul]
 apply funext;intro p
 fin_cases k <;>cases b <;>norm_num [cA,cB,auxSign,ev,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
  Complex.I_mul_I, Complex.conj_I] <;>ring
theorem actual_aux_chiral(k:Fin 4)(b:Bool):chirality*ᵥ aux k b=aux k b:=by
 unfold aux
 simp_rw [←left_single,Matrix.mulVec_add,Matrix.mulVec_smul]
 have H(v:V16):chirality*ᵥ left v=left v:=by
  ext p;rcases p with p|p <;>simp [chirality,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
 rw [H,H]
#print axioms real_basis_action
#print axioms actual_aux_real
#print axioms actual_aux_chiral
end AdS5CFT4.SUSY.MWOffShell
