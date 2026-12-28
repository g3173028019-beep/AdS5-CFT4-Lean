import AdS5CFT4.SUSY.FiniteSchurResolventFrame
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Differentiability of the actual finite complementary
inverse matrix, from its literal determinant and adjugate.
This is used only where the certified gap makes the determinant
nonzero, never treating the totalized singular inverse as a
physical resolvent. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma differentiable_det_entries(A:ℝ→Matrix I I ℂ)(t₀:ℝ)
    (D:∀i j,DifferentiableAt ℝ (fun t=>A t i j) t₀):
    DifferentiableAt ℝ (fun t=>(A t).det) t₀:=by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  have P:DifferentiableAt ℝ (fun a=>∏ i,A a (σ i) i) t₀:=
    DifferentiableAt.fun_finsetProd (u:=Finset.univ) (f:=fun i a=>A a (σ i) i) (fun i _=>D (σ i) i)
  exact P.const_mul _

lemma differentiable_adjugate_entry(A:ℝ→Matrix I I ℂ)(t₀:ℝ)
    (D:∀i j,DifferentiableAt ℝ (fun t=>A t i j) t₀)(i j:I):
    DifferentiableAt ℝ (fun t=>(A t).adjugate i j) t₀:=by
  simp_rw [Matrix.adjugate_apply]
  apply differentiable_det_entries
  intro a b
  by_cases E:a=j
  · subst a
    simpa [Matrix.updateRow_apply] using
      (differentiableAt_const :DifferentiableAt ℝ (fun _ :ℝ=>Pi.single i (1:ℂ) b) t₀)
  · simpa [Matrix.updateRow_apply,E] using D a b

theorem differentiable_inverse_entry(A:ℝ→Matrix I I ℂ)(t₀:ℝ)
    (D:∀i j,DifferentiableAt ℝ (fun t=>A t i j) t₀)(G:(A t₀).det≠0)(i j:I):
    DifferentiableAt ℝ (fun t=>(A t)⁻¹ i j) t₀:=by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((differentiable_det_entries A t₀ D).inv G).mul (differentiable_adjugate_entry A t₀ D i j)

#print axioms differentiable_inverse_entry
end AdS5CFT4.SUSY.FiniteSchur
