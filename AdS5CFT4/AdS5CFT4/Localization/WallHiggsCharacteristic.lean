import AdS5CFT4.Localization.WallHiggsMoment
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Literal FI-deformed triangular-quiver moment map spectral law. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Polynomial
open scoped BigOperators

def cumulative (ζ : ℕ → ℂ) (N j : ℕ) : ℂ :=
  ∑ k ∈ Finset.Ico (j+1) N, ζ k

theorem cumulative_succ (ζ : ℕ → ℂ) {N j : ℕ} (hj : j < N) :
    cumulative ζ (N+1) j = cumulative ζ N j + ζ N := by
  unfold cumulative
  rw [Finset.sum_Ico_succ_top (by omega : j+1 ≤ N)]

@[simp] theorem cumulative_last (ζ : ℕ → ℂ) (N : ℕ) :
    cumulative ζ (N+1) N = 0 := by simp [cumulative]

theorem shifted_char (M : Matrix (Fin k) (Fin k) ℂ) (ζ : ℂ) :
    (M + Matrix.scalar (Fin k) ζ).charpoly = M.charpoly.comp (X - C ζ) := by
  convert Matrix.charpoly_sub_scalar M (-ζ) using 2 <;> simp [sub_eq_add_neg]

theorem characteristic_fi (Q : Quiver) (ζ : ℕ → ℂ) (N : ℕ) (h : fiFlat Q ζ N) :
    (moment Q N).charpoly = ∏ j ∈ Finset.range N, (X - C (cumulative ζ N j)) := by
  induction N with
  | zero => simp [moment, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_zero]
  | succ k ih =>
    rw [char_step, h k (Nat.lt_succ_self k), shifted_char,
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))),
      Polynomial.prod_comp, Finset.prod_range_succ, cumulative_last]
    simp only [map_zero, sub_zero, sub_comp, X_comp, C_comp]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [cumulative_succ ζ (Finset.mem_range.mp hj), map_add]
    ring

theorem trace_step (Q : Quiver) (ζ : ℕ → ℂ) (N : ℕ) (h : fiFlat Q ζ N)
    {k : ℕ} (hk : k < N) :
    Matrix.trace (moment Q (k+1)) = Matrix.trace (moment Q k) + k*ζ k := by
  change Matrix.trace (Q.up k * Q.down k) = _
  rw [Matrix.trace_mul_comm, h k hk, Matrix.trace_add]
  simp [Matrix.trace, Matrix.scalar]

theorem trace_fi (Q : Quiver) (ζ : ℕ → ℂ) (N : ℕ) (h : fiFlat Q ζ N) :
    Matrix.trace (moment Q N) = ∑ k ∈ Finset.range N, (k:ℂ)*ζ k := by
  induction N with
  | zero => simp [moment]
  | succ k ih =>
    rw [trace_step Q ζ (k+1) h (Nat.lt_succ_self k),
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))), Finset.sum_range_succ]

#print axioms characteristic_fi
#print axioms trace_fi
end AdS5CFT4.Localization.WallHiggs
