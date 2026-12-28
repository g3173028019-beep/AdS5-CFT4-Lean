import AdS5CFT4.Perturbative.QSCHahnGaudinJacobian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! # Actual finite-spin Gaudin determinant cannot vanish.
The physical full-phase matrix is symmetric and strictly positive,
hence its determinant is strictly nonzero at every real root array,
in particular at the proved even-spin noncompact Bethe roots. This
establishes nondegenerate one-loop logarithmic normalization, not
the exact scalar-product determinant formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Finset Matrix
open scoped BigOperators

theorem gaudin_symmetric {n:ℕ}(r:Fin n→ℝ):
    (gaudinMatrix r).transpose=gaudinMatrix r:=by
  ext i j
  simp only [transpose_apply,gaudinMatrix,gaudinWeight]
  by_cases H:i=j
  · subst j
    rfl
  · simp only [Ne.symm H,H,if_false]
    rw [show r j-r i= -(r i-r j) by ring,neg_sq]

theorem gaudin_nonsingular {n:ℕ}(r:Fin n→ℝ):(gaudinMatrix r).det≠0:=by
  intro H
  obtain ⟨v,V,Z⟩:∃v≠0,gaudinMatrix r *ᵥ v=0:=(Matrix.exists_mulVec_eq_zero_iff).mpr H
  have P:=gaudin_positive r v V
  rw [Z] at P
  simpa only [Pi.zero_apply,mul_zero,sum_const_zero,lt_self_iff_false] using P

theorem physical_gaudin_nonsingular(M:ℕ):
    (gaudinMatrix (rootOrder (2*M))).det≠0:=gaudin_nonsingular (rootOrder (2*M))
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.physical_gaudin_nonsingular
