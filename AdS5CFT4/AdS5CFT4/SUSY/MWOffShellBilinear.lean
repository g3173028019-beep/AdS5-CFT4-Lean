import AdS5CFT4.SUSY.MWOffShellSeed
/-! Actual epsilon-epsilon translation vector and epsilon-jet
orthogonality for the selected real MW spinors, measured via the
previous literal four-dimensional Gaussian-integer table reads.
No full 32^4 expansion or postulated vector is used. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWOffShell
open IIBSpin MWFierz SchurKK ClassicalSYM
lemma bil_left_add(u v w:V32)(A:M32):bil (u+v) w A=bil u w A+bil v w A:=by
 simp [bil,add_dotProduct]
lemma bil_right_add(u v w:V32)(A:M32):bil u (v+w) A=bil u v A+bil u w A:=by
 simp [bil,Matrix.mulVec_add,dotProduct_add]
lemma bil_right_sub(u v w:V32)(A:M32):bil u (v-w) A=bil u v A-bil u w A:=by
 simp [bil,Matrix.mulVec_sub,dotProduct_sub]
lemma vec_single(i:I10)(p q:S16):
 bil (Pi.single (Sum.inl p) 1) (Pi.single (Sum.inl q) 1) (chargeC*g10 i)=read i p q:=by
 simp [bil,MWFierz.read,Matrix.mulVec_single,dotProduct,Pi.single_apply]
lemma vector_e_expand(i:I10):
 vectorBil e e i=read i p00 p00+read i p00 p11+read i p11 p00+read i p11 p11:=by
 unfold vectorBil
 rw [e_read,bil_left_add,bil_right_add,bil_right_add]
 simp only [vec_single]
 abel
lemma vector_ed_expand(i:I10):
 vectorBil e d i=read i p00 p01-read i p00 p10+read i p11 p01-read i p11 p10:=by
 unfold vectorBil
 rw [e_read,d_read,bil_left_add,bil_right_sub,bil_right_sub]
 simp only [vec_single]
 abel
theorem actual_translation_vector(i:I10):
 vectorBil e e i=if i=timeIdx then 2 else if i=(Sum.inr 4:I10) then -2 else 0:=by
 rw [vector_e_expand]
 rcases i with i|i <;>fin_cases i <;>
 norm_num [readA,readS,JA_read,JS_read,A_read,S_read,tabA,tabS,tabJA,tabJS,
  p00,p11,MWFierz.code,ev,timeIdx,Complex.I_mul_I]
theorem actual_orthogonal:vectorBil e d timeIdx=0:=by
 rw [vector_ed_expand]
 norm_num [timeIdx,readA,JS_read,A_read,tabA,tabJS,p00,p11,p01,p10,MWFierz.code,ev,Complex.I_mul_I]
#print axioms actual_translation_vector
#print axioms actual_orthogonal
end AdS5CFT4.SUSY.MWOffShell
