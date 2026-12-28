import AdS5CFT4.Perturbative.QSCHahnYangYangConvex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # True twist-two noncompact logarithmic Gaudin matrix.
The full logarithmic Bethe phase is twice the previously fixed
half-integer counting phase. Its exact directional derivative has
positive rational diagonal and opposite-sign off-diagonal scattering.
This is a physical root-coordinate Jacobian, not a norm ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Finset Matrix Real
open scoped BigOperators

def gaudinWeight {n:ℕ}(r:Fin n→ℝ)(i j:Fin n):ℝ:=2/(1+(r i-r j)^2)
def gaudinDrive {n:ℕ}(r:Fin n→ℝ)(i:Fin n):ℝ:=2/((r i)^2+1/4)
def gaudinMatrix {n:ℕ}(r:Fin n→ℝ):Matrix (Fin n) (Fin n) ℝ:=
  fun i j=>(if i=j then gaudinDrive r i+∑k,gaudinWeight r i k else 0)-gaudinWeight r i j

theorem gaudin_action {n:ℕ}(r v:Fin n→ℝ)(i:Fin n):
    (gaudinMatrix r *ᵥ v) i=
    gaudinDrive r i*v i+∑j,gaudinWeight r i j*(v i-v j):=by
  classical
  simp only [mulVec,dotProduct,gaudinMatrix,sub_mul,sum_sub_distrib,ite_mul,zero_mul,mul_sub]
  have S:(∑j:Fin n,if i=j then (gaudinDrive r i+∑k,gaudinWeight r i k)*v j else 0)=
      (gaudinDrive r i+∑k,gaudinWeight r i k)*v i:=by
    rw [sum_eq_single i]
    · simp
    · intro j _ H
      simp [Ne.symm H]
    · simp
  rw [S,←sum_mul]
  ring

theorem gaudin_quadratic {n:ℕ}(r v:Fin n→ℝ):
    ∑i,v i*(gaudinMatrix r *ᵥ v) i=
    (∑i,gaudinDrive r i*(v i)^2)+
      (1/2)*(∑i,∑j,gaudinWeight r i j*(v i-v j)^2):=by
  classical
  have W(i j:Fin n):gaudinWeight r i j=gaudinWeight r j i:=by
    simp only [gaudinWeight]
    rw [show r i-r j= -(r j-r i) by ring,neg_sq]
  have V:(∑i,∑j,v i*gaudinWeight r i j*(v i-v j))=
      ∑i,∑j,v j*gaudinWeight r i j*(v j-v i):=by
    rw [sum_comm]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    rw [W j i]
  simp_rw [gaudin_action,mul_add,mul_sum,sum_add_distrib,←mul_assoc]
  have H:(∑i,v i*gaudinDrive r i*v i)=(∑i,gaudinDrive r i*(v i)^2):=by
    exact sum_congr rfl fun i _=>by ring
  rw [H]
  have K:(∑i,∑j,gaudinWeight r i j*(v i-v j)^2)=
      (∑i,∑j,v i*gaudinWeight r i j*(v i-v j))+
      (∑i,∑j,v j*gaudinWeight r i j*(v j-v i)):=by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _=>?_ 
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _=>by ring
  rw [←V] at K
  have T:=congrArg (fun x:ℝ=>(1/2)*x) K
  change (1/2)*(∑i,∑j,gaudinWeight r i j*(v i-v j)^2)=_ at T
  simp only [mul_sum,←mul_assoc] at T
  linear_combination -T

theorem gaudin_actual_yang_yang_second {n:ℕ}(r v:Fin n→ℝ):
    ∑i,v i*(gaudinMatrix r *ᵥ v) i=2*yyLineSecond r v 0:=by
  rw [gaudin_quadratic]
  unfold yyLineSecond rootPath
  simp only [zero_mul,add_zero]
  rw [mul_add]
  congr 1
  · simp only [mul_sum,←mul_assoc]
    refine sum_congr rfl fun i _=>?_
    unfold gaudinDrive
    have A:1+(2*r i)^2≠0:=by positivity
    have B:(r i)^2+1/4≠0:=by positivity
    field_simp [A,B] <;> ring
  · simp only [mul_sum,←mul_assoc]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    unfold gaudinWeight
    ring

theorem gaudin_positive {n:ℕ}(r v:Fin n→ℝ)(N:v≠0):
    0 < ∑i,v i*(gaudinMatrix r *ᵥ v) i:=by
  classical
  rw [gaudin_quadratic]
  have D(i:Fin n):0 < gaudinDrive r i:=by unfold gaudinDrive;positivity
  have W(i j:Fin n):0 < gaudinWeight r i j:=by unfold gaudinWeight;positivity
  have h:∃i,v i≠0:=by
    by_contra! A
    exact N (funext A)
  obtain ⟨i,H⟩:=h
  have P:0 < ∑j,gaudinDrive r j*(v j)^2:=by
    apply sum_pos' (fun j _=>mul_nonneg (D j).le (sq_nonneg _))
    exact ⟨i,mem_univ _,mul_pos (D i) (sq_pos_of_ne_zero H)⟩
  have Q:0 ≤ (1/2:ℝ)*(∑i,∑j,gaudinWeight r i j*(v i-v j)^2):=by
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (W i j).le (sq_nonneg _))
  linarith
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.gaudin_actual_yang_yang_second
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.gaudin_positive
