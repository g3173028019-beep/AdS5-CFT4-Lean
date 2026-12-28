import AdS5CFT4.SUSY.CompactSU2RadialSew
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Actual projected SU(2) color matrices of the mixed
creation operators. Three even and three odd entries
are the literal traceless coordinates; their measured
CCR/CAR imply supercommuting polynomial letters. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def bb(i:Fin 3):Op 2:=![(1/2:ℂ) • (BC (0,0)-BC (1,1)),BC (0,1),BC (1,0)] i
def ff(i:Fin 3):Op 2:=![(1/2:ℂ) • (FC (0,0)-FC (1,1)),FC (0,1),FC (1,0)] i

lemma bc_comm_zero(p q:Color 2):comm (BC p) (BC q)=0:=comm_zero.mpr (BC_commute p q)
lemma bf_comm_zero(p q:Color 2):comm (BC p) (FC q)=0:=comm_zero.mpr (cross_BCFC p q)
lemma fc_anti_zero(p q:Color 2):anti (FC p) (FC q)=0:=FC_anti p q

lemma bb_comm(i j:Fin 3):Commute (bb i) (bb j):=by
  apply comm_zero.mp
  fin_cases i <;>fin_cases j <;>
    simp [bb,comm_smulL,comm_smulR,comm_subL,comm_subR,bc_comm_zero] <;>module

lemma bf_comm(i j:Fin 3):Commute (bb i) (ff j):=by
  apply comm_zero.mp
  fin_cases i <;>fin_cases j <;>
    simp [bb,ff,comm_smulL,comm_smulR,comm_subL,comm_subR,bf_comm_zero] <;>module

lemma anti_left_smul(A B:Op 2)(r:ℂ):anti (r • A) B=r • anti A B:=by
  apply LinearMap.ext
  intro x
  simp [anti,LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,map_smul,smul_add]

lemma anti_right_smul(A B:Op 2)(r:ℂ):anti A (r • B)=r • anti A B:=by
  apply LinearMap.ext
  intro x
  simp [anti,LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,map_smul,smul_add]

lemma anti_left_sub(A B C:Op 2):anti (A-B) C=anti A C-anti B C:=by
  apply LinearMap.ext
  intro x
  simp [anti,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub]
  abel

lemma ff_anti_zero(i j:Fin 3):anti (ff i) (ff j)=0:=by
  fin_cases i <;>fin_cases j <;>
    simp [ff,anti_left_smul,anti_right_smul,anti_left_sub,anti_subR,fc_anti_zero] <;>module

lemma ff_swap(i j:Fin 3):ff i*ff j= -(ff j*ff i):=by
  have H:ff i*ff j+ff j*ff i=0:=ff_anti_zero i j
  apply LinearMap.ext
  intro v
  have J:=LinearMap.congr_fun H v
  simp only [LinearMap.add_apply,LinearMap.zero_apply] at J
  simp only [LinearMap.neg_apply]
  exact eq_neg_of_add_eq_zero_left J

lemma ff_sq(i:Fin 3):ff i*ff i=0:=by
  have H:(2:ℂ) • (ff i*ff i)=0:=by
    rw [two_smul]
    exact ff_anti_zero i i
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)

abbrev Matrix2:=Matrix (Fin 2) (Fin 2) (Op 2)
def bosonMat:Matrix2:=!![bb 0,bb 1;bb 2,-bb 0]
def fermionMat:Matrix2:=!![ff 0,ff 1;ff 2,-ff 0]

lemma actual_bosonMat(i j:Fin 2):
    bosonMat i j=BC (i,j)-(if i=j then (1/2:ℂ) • TB 2 else 0):=by
  fin_cases i <;>fin_cases j <;>simp [bosonMat,bb,TB,Fin.sum_univ_two] <;>module

lemma actual_fermionMat(i j:Fin 2):fermionMat i j=FhatC (i,j):=by
  fin_cases i <;>fin_cases j <;>simp [fermionMat,ff,FhatC,TF,Fin.sum_univ_two] <;>module

#print axioms bb_comm
#print axioms bf_comm
#print axioms ff_swap
#print axioms actual_bosonMat
#print axioms actual_fermionMat
end AdS5CFT4.SUSY.CompactMixed
