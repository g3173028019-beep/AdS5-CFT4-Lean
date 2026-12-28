import AdS5CFT4.Moduli.D3Throat
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! True area determinant of an arbitrary graph along one physical
spacelike transverse coordinate. The rank-one determinant lemma is
proved with actual rectangular matrix multiplication, reused in the
three-dimensional external graph and the eight-dimensional IIB lift. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT
open Matrix Finset Real
open scoped Matrix BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def rankGram(d p:ι→ℝ)(A:ℝ):Matrix ι ι ℝ:=Matrix.diagonal d+A • Matrix.vecMulVec p p
def col(d p:ι→ℝ):Matrix ι (Fin 1) ℝ:=fun i _=>p i/d i
def row(p:ι→ℝ)(A:ℝ):Matrix (Fin 1) ι ℝ:=fun _ j=>A*p j

theorem rank_factor(d p:ι→ℝ)(A:ℝ)(nz:∀i,d i≠0):
    rankGram d p A=Matrix.diagonal d*(1+col d p*row p A):=by
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [rankGram,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    Matrix.mul_apply,Fin.sum_univ_one,col,row]
  by_cases h:i=j <;>simp [Matrix.diagonal_apply,Matrix.one_apply,h] <;>field_simp [nz i,nz j] <;>ring

theorem rank_det(d p:ι→ℝ)(A:ℝ)(nz:∀i,d i≠0):
    (rankGram d p A).det=(∏i,d i)*(1+A*∑i,p i^2/d i):=by
  rw [rank_factor d p A nz,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_one_add_mul_comm,Matrix.det_fin_one]
  congr 1
  simp [Matrix.mul_apply,col,row,←Finset.mul_sum]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

#print axioms rank_factor
#print axioms rank_det
end AdS5CFT4.Moduli.TenRT
