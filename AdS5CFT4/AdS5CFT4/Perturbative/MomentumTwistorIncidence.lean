import AdS5CFT4.Perturbative.DualParkeTaylor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Actual momentum twistors of the null Ward polygon.
The real Lorentzian slice is not required: complex momentum with
x_i−x_{i+1}=λ_i ṽ_i is the previously verified null incidence.
In the present bispinor convention define μ_i=x_iᵀ ε λ_i.
The literal Z_i=(λ_i,μ_i) is incident to both line planes, and
the determinant of four such columns gives the true dual interval
times the two angle brackets, without imposing this identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Matrix
def eps:Mat:=!![0,1;-1,0]
theorem eps_det:eps.det=1:=by norm_num [eps,Matrix.det_fin_two]
def mu (x:Mat) (u:Weyl):Weyl:=(x.transpose*eps)*ᵥu
theorem mom_mu_zero (u v:Weyl):mu (mom u v) u=0:=by
  funext i
  fin_cases i <;>simp [mu,mom,eps,Matrix.vecMulVec,Matrix.mul_apply,mulVec,dotProduct,Fin.sum_univ_two] <;>ring
theorem incidence {x y:Mat} {u v:Weyl} (H:x-y=mom u v):mu x u=mu y u:=by
  have A:=mom_mu_zero u v
  rw [←H] at A
  unfold mu at *
  rw [transpose_sub,sub_mul,sub_mulVec] at A
  exact sub_eq_zero.mp A
abbrev Z:=Weyl×Weyl
def line (x:Mat) (u:Weyl):Z:=(u,mu x u)
def actualZ {n:ℕ} (p:Polygon n) (i:ℕ):Z:=line (p.x i) (p.u i)
theorem actual_incidence {n:ℕ} (p:Polygon n) {i:ℕ} (I:i<n):
    actualZ p i=line (p.x (i+1)) (p.u i):=by
  unfold actualZ line
  rw [incidence (p.edge i I)]
def cols (u v:Weyl):Mat:=fun i j=>if j=0 then u i else v i
theorem det_cols (u v:Weyl):(cols u v).det=angle u v:=by simp [cols,Matrix.det_fin_two,angle,mul_comm]
theorem lower_cols (x:Mat) (u v:Weyl):cols (mu x u) (mu x v)=(x.transpose*eps)*cols u v:=by
  ext i j
  fin_cases j <;>simp [cols,mu,Matrix.mul_apply,mulVec,dotProduct]
def fourBracket (a b c d:Z):ℂ:=(fromBlocks (cols a.1 b.1) (cols c.1 d.1)
  (cols a.2 b.2) (cols c.2 d.2)).det
theorem block_line_det (X Y U V:Mat):
    (fromBlocks U V (X*U) (Y*V)).det=U.det*(Y-X).det*V.det:=by
  let L:=fromBlocks (1:Mat) (0:Mat) (-X) (1:Mat)
  have LD:L.det=1:=by unfold L;simp [det_fromBlocks_zero₁₂]
  have E:L*fromBlocks U V (X*U) (Y*V)=fromBlocks U V (0:Mat) ((Y-X)*V):=by
    unfold L
    rw [fromBlocks_multiply]
    simp [sub_eq_add_neg,add_mul,neg_mul,add_comm]
  have H:=congrArg Matrix.det E
  rw [det_mul,LD,one_mul,det_fromBlocks_zero₂₁,det_mul] at H
  rw [H]
  ring
theorem fourBracket_lines (x y:Mat) (a b c d:Weyl):
    fourBracket (line x a) (line x b) (line y c) (line y d)=
      angle a b*angle c d*(y-x).det:=by
  unfold fourBracket line
  simp only [lower_cols,block_line_det,det_cols,←sub_mul,det_mul,eps_det,mul_one,←transpose_sub,det_transpose]
  ring
theorem actual_fourBracket {n:ℕ} (p:Polygon n) {i j:ℕ} (I:i<n) (J:j<n):
    fourBracket (actualZ p i) (actualZ p (i+1)) (actualZ p j) (actualZ p (j+1))=
      angle (p.u i) (p.u (i+1))*angle (p.u j) (p.u (j+1))*(p.x (j+1)-p.x (i+1)).det:=by
  rw [actual_incidence p I,actual_incidence p J]
  exact fourBracket_lines _ _ _ _ _ _
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_incidence
#print axioms AdS5CFT4.Perturbative.Twistor.actual_fourBracket
