import AdS5CFT4.Perturbative.FourMassCutGram

/-! Actual four-distance determinant and the algebraic
four-mass discriminant. External corner mass squares
are a,b,c,d and opposite dual distances are sInv,tInv.
Distinguish the real Lorentz cut domain from its complex
analytic continuation: on a real regular cut Δ<0 in
this (−+++) convention; no positivity assumption on
four-mass cross ratios was used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourMass
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]

def a(x:Fin 4→V K):K:=dist (x 0) (x 1)
def b(x:Fin 4→V K):K:=dist (x 1) (x 2)
def c(x:Fin 4→V K):K:=dist (x 2) (x 3)
def d(x:Fin 4→V K):K:=dist (x 3) (x 0)
def sInv(x:Fin 4→V K):K:=dist (x 0) (x 2)
def tInv(x:Fin 4→V K):K:=dist (x 1) (x 3)
def boxMatrix(A B C D S T:K):M K:=!![0,A,S,D;A,0,B,T;S,B,0,C;D,T,C,0]
def u(x:Fin 4→V K):K:=a x*c x/(sInv x*tInv x)
def v(x:Fin 4→V K):K:=b x*d x/(sInv x*tInv x)
def delta(x:Fin 4→V K):K:=(1-u x-v x)^2-4*u x*v x

theorem actual_box_matrix(x:Fin 4→V K):D x=boxMatrix (a x) (b x) (c x) (d x) (sInv x) (tInv x):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [D,boxMatrix,a,b,c,d,sInv,tInv,dist_self] <;> apply dist_symm

theorem actual_box_det(A B C D S T:K):
    (boxMatrix A B C D S T).det=(S*T-A*C-B*D)^2-4*A*B*C*D:=by
  rw [Matrix.det_succ_row_zero]
  norm_num [boxMatrix,Matrix.det_fin_three,Fin.sum_univ_succ,Fin.succAbove]
  ring

theorem cross_ratio_discriminant(x:Fin 4→V K)(ST:sInv x*tInv x≠0):
    (D x).det=(sInv x*tInv x)^2*delta x:=by
  rw [actual_box_matrix,actual_box_det]
  unfold delta u v
  have S:sInv x≠0:=fun h=>ST (by rw [h,zero_mul])
  have T:tInv x≠0:=fun h=>ST (by rw [h,mul_zero])
  field_simp [S,T]
  <;>ring

theorem measured_discriminant_jac(x:Fin 4→V K)(l:V K)(C:onCut x l)(ST:sInv x*tInv x≠0):
    (J x l).det^2= -16*(sInv x*tInv x)^2*delta x:=by
  rw [exact_cut_jacobian_square x l C,cross_ratio_discriminant x ST]
  ring

theorem cut_degenerates_iff(x:Fin 4→V K)(l:V K)(C:onCut x l)(ST:sInv x*tInv x≠0):
    (J x l).det=0 ↔ delta x=0:=by
  have A:=measured_discriminant_jac x l C ST
  have B: -16*(sInv x*tInv x)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ ST)
  constructor
  · intro E
    rw [E,zero_pow (by norm_num)] at A
    exact (mul_eq_zero.mp A.symm).resolve_left B
  · intro E
    rw [E,mul_zero] at A
    by_contra N
    exact (pow_ne_zero 2 N) A

theorem real_cut_domain(x:Fin 4→V ℝ)(l:V ℝ)(C:onCut x l)(ST:sInv x*tInv x≠0):
    delta x≤0:=by
  have A:=measured_discriminant_jac x l C ST
  have B:0 < 16*(sInv x*tInv x)^2:=mul_pos (by norm_num) (sq_pos_of_ne_zero ST)
  by_contra H
  have P:0<delta x:=lt_of_not_ge H
  nlinarith [sq_nonneg ((J x l).det),mul_pos B P]

theorem regular_real_domain(x:Fin 4→V ℝ)(l:V ℝ)(C:onCut x l)(ST:sInv x*tInv x≠0)
    (N:(J x l).det≠0):delta x<0:=
  lt_of_le_of_ne (real_cut_domain x l C ST) (fun h=>N ((cut_degenerates_iff x l C ST).mpr h))

#print axioms measured_discriminant_jac
#print axioms cut_degenerates_iff
#print axioms regular_real_domain
end AdS5CFT4.Perturbative.FourMass
