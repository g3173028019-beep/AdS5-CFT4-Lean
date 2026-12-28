import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Actual tensor-power color representation in finite matrix
coordinates. The stable-range trace-span proof will follow
from the distinct-color seed and literal matrix actions, not
an asserted invariant-theory black box. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators

abbrev ColorWord (N m:ℕ) := Fin m→Fin N
abbrev ColorTensor (N m:ℕ) := Matrix (ColorWord N m) (ColorWord N m) ℂ

def tensorPower {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) : ColorTensor N m :=
  Matrix.of (fun x y=>∏i:Fin m,A (x i) (y i))

theorem tensorPower_mul {N m:ℕ} (A B:Matrix (Fin N) (Fin N) ℂ) :
    tensorPower (m:=m) (A*B)=tensorPower A*tensorPower B := by
  ext x y
  simp only [tensorPower,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [prod_mul_distrib]

theorem tensorPower_diagonal {N m:ℕ} (d:Fin N→ℂ) :
    tensorPower (m:=m) (Matrix.diagonal d)=Matrix.diagonal (fun x:ColorWord N m=>∏i:Fin m,d (x i)) := by
  ext x y
  by_cases H:x=y
  · subst y;simp [tensorPower]
  · have E:∃i,x i≠y i := by by_contra! J;exact H (funext J)
    obtain ⟨i,hi⟩:=E
    rw [Matrix.diagonal_apply,if_neg H]
    change (∏j:Fin m,(Matrix.diagonal d) (x j) (y j))=0
    exact prod_eq_zero (mem_univ i) (by simp [Matrix.diagonal_apply,hi])

def countColor {N m:ℕ} (t:Fin N) (x:ColorWord N m) : ℕ :=
  ((univ:Finset (Fin m)).filter fun i=>x i=t).card

def testDiagonal {N:ℕ} (t:Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i=>if i=t then 2 else 1)

theorem tensorPower_testDiagonal {N m:ℕ} (t:Fin N) :
    tensorPower (m:=m) (testDiagonal t)=Matrix.diagonal (fun x:ColorWord N m=>(2:ℂ)^countColor t x) := by
  rw [testDiagonal,tensorPower_diagonal]
  congr 1
  funext x
  rw [←Finset.prod_filter]
  simp [countColor]

def centralizesAll {N m:ℕ} (T:ColorTensor N m) : Prop :=
  ∀A:Matrix (Fin N) (Fin N) ℂ,T*tensorPower A=tensorPower A*T

theorem nonzero_preserves_counts {N m:ℕ} (T:ColorTensor N m) (H:centralizesAll T)
    (x y:ColorWord N m) (h:T x y≠0) (t:Fin N) :
    countColor t x=countColor t y := by
  have E:=H (testDiagonal t)
  rw [tensorPower_testDiagonal] at E
  have C:=congrArg (fun M:ColorTensor N m=>M x y) E
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at C
  rw [mul_comm (T x y)] at C
  have P:=mul_right_cancel₀ h C
  have R:(2:ℝ)^countColor t y=(2:ℝ)^countColor t x := by exact_mod_cast P
  exact ((pow_right_injective₀ (by norm_num:0<(2:ℝ)) (by norm_num:(2:ℝ)≠1)) R).symm

#print axioms tensorPower_mul
#print axioms tensorPower_diagonal
#print axioms nonzero_preserves_counts
end AdS5CFT4.SUSY.StableColor
