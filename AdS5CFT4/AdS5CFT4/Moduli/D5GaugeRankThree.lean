import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
/-! A decomposable internal two-form and a rank-one mixed-electric
perturbation. The actual internal four-dimensional determinant
reduces by the exact rectangular determinant identity to three
dimensions. This records its full low-degree polynomial, avoiding
a large brute-force six-coordinate determinant expansion. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Matrix Finset
open scoped BigOperators
abbrev V4:=Fin 4→ℝ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℝ

def dot4(a b:V4):ℝ:=∑i,a i*b i
def areaSq(a b:V4):ℝ:=dot4 a a*dot4 b b-(dot4 a b)^2
def gram3(a b k:V4):ℝ:=
    dot4 a a*dot4 b b*dot4 k k+2*dot4 a b*dot4 a k*dot4 b k-
    dot4 a a*(dot4 b k)^2-dot4 b b*(dot4 a k)^2-dot4 k k*(dot4 a b)^2

theorem dot_comm(a b:V4):dot4 a b=dot4 b a:=by unfold dot4;apply sum_congr rfl;intro i _;ring

def wedge(a b:V4):M4:=vecMulVec a b-vecMulVec b a
def rankU(a b k:V4):Matrix (Fin 4) (Fin 3) ℝ:=fun i j=> ![a i,b i,k i] j
def rankV(t q P:ℝ)(a b k:V4):Matrix (Fin 3) (Fin 4) ℝ:=
    fun i j=> ![t*q*b j,-t*q*a j,t^2*P*k j] i

theorem actual_rank_UV(t q P:ℝ)(a b k:V4):
    rankU a b k*rankV t q P a b k=(t*q) • wedge a b+(t^2*P) • vecMulVec k k:=by
  ext i j
  simp [rankU,rankV,Matrix.mul_apply,Fin.sum_univ_three,wedge,Matrix.vecMulVec_apply]
  ring

theorem actual_rank_VU(t q P:ℝ)(a b k:V4):
    rankV t q P a b k*rankU a b k=
      !![t*q*dot4 a b,t*q*dot4 b b,t*q*dot4 b k;
         -t*q*dot4 a a,-t*q*dot4 a b,-t*q*dot4 a k;
         t^2*P*dot4 a k,t^2*P*dot4 b k,t^2*P*dot4 k k]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [rankU,rankV,Matrix.mul_apply,dot4,Fin.sum_univ_four] <;>ring

theorem true_rank_three_det(t q P:ℝ)(a b k:V4):
    ((1:M4)+(t*q) • wedge a b+(t^2*P) • vecMulVec k k).det=
      1+t^2*(q^2*areaSq a b+P*dot4 k k)+t^4*q^2*P*gram3 a b k:=by
  rw [add_assoc,←actual_rank_UV,Matrix.det_one_add_mul_comm,actual_rank_VU,Matrix.det_fin_three]
  simp [Matrix.one_apply,areaSq,gram3]
  ring

#print axioms actual_rank_UV
#print axioms true_rank_three_det
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
