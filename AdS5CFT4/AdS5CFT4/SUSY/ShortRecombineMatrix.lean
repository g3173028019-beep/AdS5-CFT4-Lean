import AdS5CFT4.SUSY.LongGapMatrix

/-! The remaining actual compact su(2|1) matrix brackets
needed for a genuine semishort recombination test. Both
orientations are fixed by the original supertwistor carrier,
including the sign of its conjugate west spinor. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix

theorem h0_q0(side:Bool):
 superBracket false true (h side 0) (q side 0)=0:=by
 cases side <;>norm_num [h,root,q,ac_formula,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul]
theorem h1_q1(side:Bool):
 superBracket false true (h side 1) (q side 1)=0:=by
 cases side <;>norm_num [h,root,q,ac_formula,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul]
theorem h1_q0(side:Bool):
 superBracket false true (h side 1) (q side 0)= -q side 0:=by
 cases side <;>norm_num [h,root,q,ac_formula,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul]
theorem h1_jm(side:Bool):
 superBracket false false (h side 1) (jm side)=jm side:=by
 cases side <;>norm_num [h,root,jm,ac_formula,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul]
theorem jm_q0(side:Bool):
 superBracket false true (jm side) (q side 0)=q side 1:=by
 cases side <;>norm_num [jm,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem jm_q1(side:Bool):
 superBracket false true (jm side) (q side 1)=0:=by
 cases side <;>norm_num [jm,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem qq_zero(side:Bool)(i j:Fin 2):
 superBracket true true (q side i) (q side j)=0:=by
 cases side <;>fin_cases i <;>fin_cases j <;>
  norm_num [q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]

#print axioms h0_q0
#print axioms h1_q1
#print axioms h1_q0
#print axioms h1_jm
#print axioms jm_q0
#print axioms jm_q1
#print axioms qq_zero
end AdS5CFT4.SUSY.Super.Gap
