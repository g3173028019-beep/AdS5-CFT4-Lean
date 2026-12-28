import AdS5CFT4.Protected.SO6TwentySmallRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank.Twenty
open Matrix Finset Real
abbrev Mat(m n:ℕ):=Matrix (Fin m) (Fin n) ℝ
def rawH(n:ℝ):Mat 4 4:=!![12*n,-4*n,24,8;-4*n,8*n,-24,-8;8,4,12*n,4*n;-4,-12,0,0]
def R₂:Mat 2 4:=!![1/2,-1/2,1,0;0,1,0,1]
def R₃:Mat 3 4:=!![1,-2,0,0;0,1/2,1,0;0,1,0,1]
def red₂:Mat 2 2:=!![48,16;-24,-8]
def red₃:Mat 3 3:=!![60,72,24;2,24,8;-16,-24,-8]
theorem literal_coords₂(X:Fields 2)(hx:∀s,(X s).trace=0)(a b c e:ℂ):
 a*twA X+b*twB X+c*twC X+e*twE X=(a/2-b/2+c)*twC X+(b+e)*twE X:=by
 rw [(tw_rank2 X hx).1,(tw_rank2 X hx).2];ring
theorem literal_coords₃(X:Fields 3)(hx:∀s,(X s).trace=0)(a b c e:ℂ):
 a*twA X+b*twB X+c*twC X+e*twE X=(a-2*b)*twA X+(b/2+c)*twC X+(b+e)*twE X:=by
 linear_combination (b/2)*tw_rank3 X hx
theorem descends₂:R₂*rawH 2=red₂*R₂:=by
 ext i j;fin_cases i <;> fin_cases j <;>norm_num [Matrix.mul_apply,Fin.sum_univ_succ,rawH,R₂,red₂]
theorem descends₃:R₃*rawH 3=red₃*R₃:=by
 ext i j;fin_cases i <;> fin_cases j <;>norm_num [Matrix.mul_apply,Fin.sum_univ_succ,rawH,R₃,red₃]
theorem char₂(t:ℝ):(diagonal (fun _=>t)-red₂).det=t*(t-40):=by
 norm_num [red₂,Matrix.det_fin_two,Matrix.diagonal_apply] <;>ring
theorem char₃(t:ℝ):(diagonal (fun _=>t)-red₃).det=t*(t^2-76*t+1200):=by
 norm_num [red₃,Matrix.det_fin_three,Matrix.diagonal_apply] <;>ring
theorem distinct_roots₃:
 0<38-2*sqrt 61 ∧ 38-2*sqrt 61<38+2*sqrt 61 ∧
 (38-2*sqrt 61)^2-76*(38-2*sqrt 61)+1200=0 ∧ (38+2*sqrt 61)^2-76*(38+2*sqrt 61)+1200=0:=by
 have S:0<sqrt 61:=sqrt_pos.2 (by norm_num)
 have Q:sqrt 61^2=61:=sq_sqrt (by norm_num)
 refine ⟨by nlinarith,by linarith,?_,?_⟩ <;>nlinarith
def v₃(t:ℝ):Fin 3→ℝ:=![6*(t-100),376-7*t,72]
theorem eigen₃(t:ℝ)(h:t^2-76*t+1200=0):red₃.mulVec (v₃ t)=t • v₃ t:=by
 funext i;fin_cases i <;>simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,red₃,v₃,Pi.smul_apply,smul_eq_mul] <;>norm_num <;> nlinarith
theorem eigen_vec_nonzero(t:ℝ):v₃ t≠0:=by
 intro H;have P:=congrFun H 2;norm_num [v₃] at P
#print axioms literal_coords₂
#print axioms literal_coords₃
#print axioms descends₂
#print axioms descends₃
#print axioms distinct_roots₃
#print axioms eigen₃
end AdS5CFT4.Protected.SixSinglet.SmallRank.Twenty
