import Mathlib
/-! Oriented mixing of three active scalars and the radial gauge field in the D3–D5 system. See arXiv:1611.04603v2. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex BigOperators
abbrev M4:=Matrix (Fin 4) (Fin 4) ℂ
abbrev M2:=Matrix (Fin 2) (Fin 2) ℂ
def eps(a i b:Fin 4):ℂ:=
 if (a=0∧i=1∧b=2)∨(a=1∧i=2∧b=0)∨(a=2∧i=0∧b=1) then 1
 else if (a=0∧i=2∧b=1)∨(a=2∧i=1∧b=0)∨(a=1∧i=0∧b=2) then -1 else 0
def sourceT(i:Fin 3):M4:=fun a b=>Complex.I*
 (eps a i.castSucc b+(if a=i.castSucc∧b=3 then 1 else 0)-
    (if a=3∧b=i.castSucc then 1 else 0))
def T1:M4:=!![0,0,0,I;0,0,-I,0;0,I,0,0;-I,0,0,0]
def T2:M4:=!![0,0,I,0;0,0,0,I;-I,0,0,0;0,-I,0,0]
def T3:M4:=!![0,-I,0,0;I,0,0,0;0,0,0,I;0,0,-I,0]
def alternateT3:M4:=!![0,-I,0,0;I,0,0,0;0,0,0,-I;0,0,I,0]
def T:Fin 3→M4:=![T1,T2,T3]
theorem actual_source(i:Fin 3):sourceT i=T i:=by
 fin_cases i <;>ext a b <;>fin_cases a <;>fin_cases b <;>
  norm_num [sourceT,eps,T,T1,T2,T3]
theorem comm12:T1*T2-T2*T1=(2*I) • T3:=by
 ext a b;fin_cases a <;>fin_cases b <;>
  norm_num [T1,T2,T3,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I] <;>rw [mul_assoc,Complex.I_mul_I] <;>norm_num
theorem alternate_comm_ne:T1*T2-T2*T1≠(2*I) • alternateT3:=by
 intro eq
 have H:=congrArg (fun A:M4=>A 2 3) eq
 norm_num [T1,T2,alternateT3,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I] at H
 rw [mul_assoc,Complex.I_mul_I] at H
 norm_num at H
def U0:M4:=!![-I,0,0,I;1,0,0,1;0,I,I,0;0,-1,1,0]
def P1:M4:=!![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0]
def P2:M4:=!![0,-I,0,0;I,0,0,0;0,0,0,-I;0,0,I,0]
def P3:M4:=!![1,0,0,0;0,-1,0,0;0,0,1,0;0,0,0,-1]
def P:Fin 3→M4:=![P1,P2,P3]
theorem U0_left:U0ᴴ*U0=(2:ℂ)•(1:M4):=by
 ext a b;fin_cases a <;>fin_cases b <;>
  norm_num [U0,Matrix.mul_apply,Fin.sum_univ_four,Matrix.conjTranspose_apply,
    Matrix.one_apply,Complex.I_mul_I]
theorem U0_right:U0*U0ᴴ=(2:ℂ)•(1:M4):=by
 ext a b;fin_cases a <;>fin_cases b <;>
  norm_num [U0,Matrix.mul_apply,Fin.sum_univ_four,Matrix.conjTranspose_apply,
    Matrix.one_apply,Complex.I_mul_I]
theorem actual_intertwiner(i:Fin 3):sourceT i*U0=U0*P i:=by
 rw [actual_source]
 fin_cases i <;>ext a b <;>fin_cases a <;>fin_cases b <;>
  norm_num [T,T1,T2,T3,P,P1,P2,P3,U0,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I]
theorem alternate_intertwiner_ne:alternateT3*U0≠U0*P3:=by
 intro H
 have E:=congrArg (fun A:M4=>A 2 1) H
 norm_num [alternateT3,U0,P3,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I] at E
 have J:=congrArg Complex.im E
 norm_num at J
#print axioms actual_source
#print axioms alternate_comm_ne
#print axioms U0_left
#print axioms U0_right
#print axioms actual_intertwiner
#print axioms alternate_intertwiner_ne
end AdS5CFT4.SUSY.RankHard
