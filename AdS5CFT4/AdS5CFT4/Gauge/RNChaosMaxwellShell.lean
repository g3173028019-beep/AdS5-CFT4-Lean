import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
/-! True finite electric two-form and Maxwell shell matching under
the charged Kruskal null shift V→V+h(x). The metric is the literal
pullback of 2A dU dV+B dx_i² and F of C dU∧dV at U=0. Although
extra F_{Ui} components appear, both tangential F and densitized
normal F^{Ui} match exactly. This is the selected source-free
Maxwell junction, not a general distributional nonlinear shock. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real Matrix
abbrev Idx:=Fin 5
abbrev Vec:=Idx→ℝ
abbrev HessVec:=Fin 3→ℝ
def shiftV(g:HessVec)(v:Vec):ℝ:=v 1+g 0*v 2+g 1*v 3+g 2*v 4
def shellMetric(A B:ℝ)(g:HessVec):Matrix Idx Idx ℝ:=
  !![0,A,A*g 0,A*g 1,A*g 2;A,0,0,0,0;A*g 0,0,B,0,0;A*g 1,0,0,B,0;A*g 2,0,0,0,B]
def shellInverse(A B:ℝ)(g:HessVec):Matrix Idx Idx ℝ:=
  !![0,1/A,0,0,0;1/A,((g 0)^2+(g 1)^2+(g 2)^2)/B,-g 0/B,-g 1/B,-g 2/B;
    0,-g 0/B,1/B,0,0;0,-g 1/B,0,1/B,0;0,-g 2/B,0,0,1/B]
def shellField(C:ℝ)(g:HessVec):Matrix Idx Idx ℝ:=
  !![0,C,C*g 0,C*g 1,C*g 2;-C,0,0,0,0; -C*g 0,0,0,0,0; -C*g 1,0,0,0,0; -C*g 2,0,0,0,0]
theorem true_shell_metric(A B:ℝ)(g:HessVec)(v w:Vec):
    (∑i:Idx,∑j:Idx,v i*shellMetric A B g i j*w j)=
    A*(v 0*shiftV g w+shiftV g v*w 0)+B*(v 2*w 2+v 3*w 3+v 4*w 4):=by
  norm_num [Fin.sum_univ_succ,shellMetric,shiftV]
  ring
theorem true_shell_field(C:ℝ)(g:HessVec)(v w:Vec):
    (∑i:Idx,∑j:Idx,v i*shellField C g i j*w j)=
    C*(v 0*shiftV g w-shiftV g v*w 0):=by
  norm_num [Fin.sum_univ_succ,shellField,shiftV]
  ring
theorem true_shell_inverse {A B:ℝ}(an:A≠0)(bn:B≠0)(g:HessVec):
    shellMetric A B g*shellInverse A B g=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [shellMetric,shellInverse,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    field_simp [an,bn] <;>ring
theorem shell_determinant(A B:ℝ)(g:HessVec):(shellMetric A B g).det= -A^2*B^3:=by
  let M:=shellMetric A B g
  let T:Matrix (Fin 4) (Fin 4) ℝ:=!![A,A*g 0,A*g 1,A*g 2;0,B,0,0;0,0,B,0;0,0,0,B]
  have E:M.submatrix (1:Idx).succAbove Fin.succ=T:=by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [M,T,shellMetric,Fin.succAbove]
  have TT:T.IsUpperTriangular:=by
    intro i j H
    fin_cases i <;>fin_cases j <;>norm_num at H <;>norm_num [T]
  have R:T.det=A*B^3:=by
    rw [Matrix.det_of_isUpperTriangular TT]
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    change A*(B*(B*(B*1)))=A*B^3
    ring
  change M.det=_
  rw [Matrix.det_succ_row M 1]
  have row(j:Idx):M 1 j=if j=0 then A else 0:=by unfold M shellMetric;fin_cases j <;>norm_num
  simp_rw [row]
  norm_num [Fin.sum_univ_succ]
  rw [E,R];ring
def raisedNormal(A B C:ℝ)(g:HessVec)(j:Idx):ℝ:=
  ∑a:Idx,∑b:Idx,shellInverse A B g 0 a*shellInverse A B g j b*shellField C g a b
theorem actual_raised_normal {A B:ℝ}(an:A≠0)(C:ℝ)(g:HessVec)(j:Idx):
    raisedNormal A B C g j=if j=1 then -C/A^2 else 0:=by
  fin_cases j <;>norm_num [raisedNormal,Fin.sum_univ_succ,shellInverse,shellField] <;>
    field_simp [an] <;>ring
theorem actual_Maxwell_junction {A B:ℝ}(an:A≠0)(C:ℝ)(g:HessVec):
    (∀v w:Vec,v 0=0→w 0=0→(∑i:Idx,∑j:Idx,v i*shellField C g i j*w j)=0) ∧
    ∀j:Idx,Real.sqrt (-(shellMetric A B g).det)*raisedNormal A B C g j=
      Real.sqrt (-(shellMetric A B (0:HessVec)).det)*raisedNormal A B C 0 j:=by
  constructor
  · intro v w V W;rw [true_shell_field,V,W];ring
  · intro j
    rw [actual_raised_normal an,actual_raised_normal an,shell_determinant,shell_determinant]
#print axioms true_shell_metric
#print axioms true_shell_inverse
#print axioms actual_Maxwell_junction
end AdS5CFT4.Gauge.RNChaos
