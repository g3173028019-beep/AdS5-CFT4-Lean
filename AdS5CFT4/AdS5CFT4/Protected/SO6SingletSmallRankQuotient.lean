import AdS5CFT4.Protected.SO6SingletSmallRankFields
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! True finite-rank operator on the quotient of the four
original trace polynomials. The independently measured
D₂/G entries are historical source inputs; this module
does not assume the full 4×4 matrix has physical rank 4. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset
abbrev Mat(m n:ℕ):=Matrix (Fin m) (Fin n) ℝ

def G2:Mat 4 4:=!![720,0,1440,720;0,1440,0,1440;1440,0,2880,1440;720,1440,1440,2160]
def G3:Mat 4 4:=!![4000,-320,7040,4160;-320,8320,1280,7040;7040,1280,19200,5760;4160,7040,5760,12480]
def H(N:ℝ):Mat 4 4:=(1/(2*N):ℝ)•!![18*N,-4*N,24,20;-4*N,8*N,-24,-20;14,4,24*N,4*N;-4,-24,0,0]

/-- Coefficients of (C,E) and (A,C,E) in the literal field
identities proved in SmallRankFields. -/
def R2:Mat 2 4:=!![1/2,-1/2,1,0;0,1,0,1]
def R3:Mat 3 4:=!![1,-2,0,0;0,1/2,1,0;0,1,0,1]
def I2:Mat 4 2:=!![0,0;0,0;1,0;0,1]
def I3:Mat 4 3:=!![1,0,0;0,0,0;0,1,0;0,0,1]
def g2:Mat 2 2:=!![2880,1440;1440,2160]
def g3:Mat 3 3:=!![4000,7040,4160;7040,19200,5760;4160,5760,12480]
def h2:Mat 2 2:=!![18,7;-6,-5]
def h3:Mat 3 3:=!![13,12,10;4/3,10,1/3;-8/3,-4,-10/3]

theorem quotient2:
 R2*I2=1 ∧ R2*H 2=h2*R2 ∧ R2.transpose*g2*R2=G2 ∧
 h2.transpose*g2=g2*h2:=by
 refine ⟨?_,?_,?_,?_⟩ <;>ext i j <;>
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,H,Matrix.smul_apply,smul_eq_mul] <;>
  fin_cases i <;>fin_cases j <;>norm_num [R2,I2,G2,g2,h2]

theorem quotient3:
 R3*I3=1 ∧ R3*H 3=h3*R3 ∧ R3.transpose*g3*R3=G3 ∧
 h3.transpose*g3=g3*h3:=by
 refine ⟨?_,?_,?_,?_⟩ <;>ext i j <;>
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,H,Matrix.smul_apply,smul_eq_mul] <;>
  fin_cases i <;>fin_cases j <;>norm_num [R3,I3,G3,g3,h3]

theorem gram2_nonzero:g2.det=4147200:=by norm_num [g2,Matrix.det_fin_two]
theorem gram3_nonzero:g3.det=212336640000:=by norm_num [g3,Matrix.det_fin_three]

theorem physical_rank2_characteristic(t:ℝ):
 (diagonal (fun _=>t)-h2).det=(t-16)*(t+3):=by
 norm_num [h2,Matrix.det_fin_two,Matrix.diagonal_apply];ring
theorem physical_rank3_characteristic(t:ℝ):
 (diagonal (fun _=>t)-h3).det=(3*t^3-59*t^2+196*t+480)/3:=by
 norm_num [h3,Matrix.det_fin_three,Matrix.diagonal_apply];ring

#print axioms quotient2
#print axioms quotient3
#print axioms gram2_nonzero
#print axioms gram3_nonzero
#print axioms physical_rank2_characteristic
#print axioms physical_rank3_characteristic
end AdS5CFT4.Protected.SixSinglet.SmallRank
