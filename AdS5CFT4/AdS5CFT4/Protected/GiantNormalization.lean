import AdS5CFT4.Protected.GiantExtremal
import Mathlib.Analysis.Real.Sqrt

/-! # Unit normalization of the extremal giant coupling
Each local operator is divided by the positive square root of its *own* measured
Gaussian two-point function, not by a free parameter or the norm of the product.
Identical incoming rows are two externally specified operators, with no extra 2!.
This does not normalize a bulk D-brane action or restore spacetime propagators. -/
noncomputable section
namespace AdS5CFT4.Protected.Giant
open SymmetricRow Gaussian
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly)

def twoPoint {N : ℕ} (O : MatrixPoly N) : ℝ := (inner O O).re

def normalized {N : ℕ} (A B C : MatrixPoly N) : ℂ :=
  inner C (A*B) / ((Real.sqrt (twoPoint A) * Real.sqrt (twoPoint B) *
                               Real.sqrt (twoPoint C):ℝ):ℂ)

theorem positive_row (r j : ℕ) : 0 < twoPoint (row (r+1) j) := by
  unfold twoPoint
  rw [(actual_giant_norms (r+1) j).1]
  simpa using (show (0:ℝ) < (r+1).ascFactorial j by exact_mod_cast Nat.ascFactorial_pos r j)

private theorem positive_ratio (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    c / (Real.sqrt a * Real.sqrt b * Real.sqrt c) = Real.sqrt (c/(a*b)) := by
  rw [Real.sqrt_div hc.le,Real.sqrt_mul ha.le]
  have h₁ := Real.sq_sqrt hc.le
  have a₀ := (Real.sqrt_pos.mpr ha).ne'
  have b₀ := (Real.sqrt_pos.mpr hb).ne'
  have c₀ := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  nlinarith

/-- Normalized exact U(N) giant/giant/giant extremal correlator at N=r+1. -/
theorem normalized_row_extremal (r j k : ℕ) :
    normalized (row (r+1) j) (row (r+1) k) (row (r+1) (j+k)) =
      (Real.sqrt (((r+1).ascFactorial (j+k):ℝ) /
        (((r+1).ascFactorial j:ℝ)*((r+1).ascFactorial k:ℝ))):ℂ) := by
  rw [normalized,row_extremal]
  unfold twoPoint
  simp only [(actual_giant_norms _ _).1,Complex.natCast_re]
  rw [← Complex.ofReal_natCast, ←Complex.ofReal_div,positive_ratio]
  all_goals exact_mod_cast (Nat.ascFactorial_pos _ _)

end AdS5CFT4.Protected.Giant
#print axioms AdS5CFT4.Protected.Giant.positive_row
#print axioms AdS5CFT4.Protected.Giant.normalized_row_extremal
