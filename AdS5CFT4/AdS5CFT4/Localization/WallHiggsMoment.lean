import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Classical complex moment maps of the T[SU(N)] triangular quiver.
The 3d physical quiver identification is input.  The matrix constraints
and their nilpotent flavor moment map are actual finite matrices. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix
open Polynomial

structure Quiver where
  up : ∀ k : ℕ, Matrix (Fin (k+1)) (Fin k) ℂ
  down : ∀ k : ℕ, Matrix (Fin k) (Fin (k+1)) ℂ

def moment (Q : Quiver) : (k : ℕ) → Matrix (Fin k) (Fin k) ℂ
  | 0 => 0
  | k+1 => Q.up k * Q.down k

def flat (Q : Quiver) (N : ℕ) : Prop :=
  ∀ k < N, Q.down k * Q.up k = moment Q k

def fiFlat (Q : Quiver) (ζ : ℕ → ℂ) (N : ℕ) : Prop :=
  ∀ k < N, Q.down k * Q.up k = moment Q k + Matrix.scalar (Fin k) (ζ k)

theorem rectangular_pow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (k+1)) ℂ) (j : ℕ) :
    (A*B)^(j+1) = A*(B*A)^j*B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ _ (j+1), ih, pow_succ (B*A) j]
    simp only [Matrix.mul_assoc]

theorem nilpotent_flavor (Q : Quiver) (N : ℕ) (h : flat Q N) :
    (moment Q N)^N = 0 := by
  induction N with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    rw [show moment Q (k+1) = Q.up k * Q.down k from rfl, rectangular_pow,
      h k (Nat.lt_succ_self k), ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))]
    simp

theorem char_step (Q : Quiver) (k : ℕ) :
    (moment Q (k+1)).charpoly = X * (Q.down k * Q.up k).charpoly := by
  rw [show moment Q (k+1) = Q.up k * Q.down k from rfl,
    Matrix.charpoly_mul_comm_of_le _ _ (by simp)]
  simp

theorem characteristic_zero (Q : Quiver) (N : ℕ) (h : flat Q N) :
    (moment Q N).charpoly = X^N := by
  induction N with
  | zero => simp [moment, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_zero]
  | succ k ih =>
    rw [char_step, h k (Nat.lt_succ_self k),
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))), pow_succ']
#print axioms nilpotent_flavor
#print axioms characteristic_zero
end AdS5CFT4.Localization.WallHiggs
