import AdS5CFT4.Moduli.D3Throat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Four-mass one-loop scalar box maximal cut in actual
dual momentum coordinates. Primary physical setting:
Britto–Cachazo–Feng, hep-th/0412103. All four internal
propagators are massless, while four corner invariants
are unconstrained (not the massless four-point box).
Use the original Lorentz form (−+++), also over ℂ.
No residue denominator or cross-ratio discriminant is
assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourMass
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
abbrev V(K:Type*):=Fin 4→K
abbrev M(K:Type*):=Matrix (Fin 4) (Fin 4) K

def sign(μ:Fin 4):K:=if μ=0 then -1 else 1
def η(K:Type*)[Field K]:M K:=Matrix.diagonal (fun μ:Fin 4=>if μ=0 then -1 else 1)
def dot(u v:V K):K:=∑ μ:Fin 4,sign μ*u μ*v μ
def sq(u:V K):K:=dot u u
def dist(x y:V K):K:=sq (x-y)
def D(x:Fin 4→V K):M K:=fun i j=>dist (x i) (x j)
def Y(x:Fin 4→V K)(l:V K):M K:=fun i μ=>l μ-x i μ
def onCut(x:Fin 4→V K)(l:V K):Prop:=∀i,sq (l-x i)=0
def gram(x:Fin 4→V K)(l:V K):M K:=fun i j=>dot (l-x i) (l-x j)
def J(x:Fin 4→V K)(l:V K):M K:=fun i μ=>2*sign μ*Y x l i μ

theorem real_convention(u v:V ℝ):dot u v=AdS5CFT4.Moduli.minkowski4 u v:=rfl

theorem actual_polar(u v:V K):sq (u-v)=sq u+sq v-2*dot u v:=by
  unfold sq dot
  simp only [Pi.sub_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl;intro j _
  ring

theorem dist_symm(u v:V K):dist u v=dist v u:=by
  unfold dist sq dot
  apply sum_congr rfl;intro j _
  simp only [Pi.sub_apply]
  ring
theorem dist_self(u:V K):dist u u=0:=by simp [dist,sq,dot]

theorem measured_gram(x:Fin 4→V K)(l:V K)(C:onCut x l):
    gram x l=(-1/2:K)•D x:=by
  ext i j
  have A:=actual_polar (l-x i) (l-x j)
  have E:(l-x i)-(l-x j)=x j-x i:=by funext μ;simp only [Pi.sub_apply];ring
  rw [E,C i,C j] at A
  change dist (x j) (x i)=0+0-2*dot (l-x i) (l-x j) at A
  rw [dist_symm (x j) (x i)] at A
  change dot (l-x i) (l-x j)=(-1/2:K)*dist (x i) (x j)
  linear_combination (1/2:K)*A

theorem gram_contraction(x:Fin 4→V K)(l:V K):
    gram x l=Y x l*η K*(Y x l)ᵀ:=by
  ext i j
  rw [Matrix.mul_apply]
  simp only [gram,dot,Y,η,sign,Matrix.mul_diagonal,Matrix.transpose_apply,Pi.sub_apply]
  apply sum_congr rfl;intro μ _
  ring

theorem η_det:(η K).det= -1:=by
  unfold η
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

theorem jac_contraction(x:Fin 4→V K)(l:V K):
    J x l=(2:K)•(Y x l*η K):=by
  ext i j
  simp only [J,Y,η,sign,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  ring

theorem exact_gram_det(x:Fin 4→V K)(l:V K):
    (gram x l).det= -((Y x l).det)^2:=by
  rw [gram_contraction,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,η_det]
  ring

theorem exact_J_det(x:Fin 4→V K)(l:V K):
    (J x l).det= -16*(Y x l).det:=by
  rw [jac_contraction,Matrix.det_smul,Matrix.det_mul,η_det]
  norm_num <;>ring

theorem exact_cut_jacobian_square(x:Fin 4→V K)(l:V K)(C:onCut x l):
    (J x l).det^2= -16*(D x).det:=by
  have A:=congrArg Matrix.det (measured_gram x l C)
  rw [exact_gram_det,Matrix.det_smul] at A
  norm_num at A
  rw [exact_J_det]
  linear_combination -256*A

#print axioms exact_cut_jacobian_square
end AdS5CFT4.Perturbative.FourMass
