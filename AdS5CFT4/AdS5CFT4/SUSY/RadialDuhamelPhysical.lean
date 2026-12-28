import AdS5CFT4.SUSY.RadialDuhamelDerivative
import AdS5CFT4.SUSY.FiniteSchurMarginalPath
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Basis
/-! Actual finite-rank regulated radial transfer at arbitrary
coupling, with operator-norm derivative obtained from the
literal finite matrix entries. The normalized raw marginal
source derivative is exactly −2π² C, including prescribed
frame/contact terms. No simple eigenvalue hypothesis. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix Real FiniteSchur
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

lemma matrix_entry_sum(Q:HMat I):
    Q=∑i,∑j,Q i j • Matrix.single i j (1:ℂ):=by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Q]
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]

theorem actual_matrix_entry_derivative(H:ℝ→HMat I)(D:HMat I)(t:ℝ)
    (h:∀i j,HasDerivAt (fun u=>H u i j) (D i j) t):
    HasDerivAt H D t:=by
  have R:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ)
    (fun j _=>(h i j).smul_const (Matrix.single i j (1:ℂ))))
  have L:(∑i,∑j,fun u=>H u i j • Matrix.single i j (1:ℂ))=H:=by
    funext u
    simp only [Finset.sum_apply]
    exact (matrix_entry_sum (H u)).symm
  rw [L,←matrix_entry_sum D] at R
  exact R

def physicalRadial(H:ℝ→HMat I)(τ t:ℝ):HMat I:=exp (-τ • H t)

lemma actual_marginal_matrix_real(C:HMat I):marginalMatrix C=(-(2*π^2):ℝ) • C:=by
  ext i j
  rw [marginalMatrix,MarginalSpectral.actual_cylinder_read]
  simp [Matrix.smul_apply,neg_smul]

theorem actual_radial_marginal_derivative(H:ℝ→HMat I)(C:HMat I)(τ t:ℝ)
    (h:∀i j,HasDerivAt (fun u=>H u i j) (marginalMatrix C i j) t):
    HasDerivAt (physicalRadial H τ) ((2*π^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)) t:=by
  have D:=actual_matrix_entry_derivative H (marginalMatrix C) t h
  have J:=actual_exponential_path_derivative (fun u=> -τ • H u) t
    (-τ • marginalMatrix C) (D.const_smul (-τ))
  rw [actual_marginal_matrix_real,smul_smul,
    show -τ* -(2*π^2)=2*π^2*τ by ring,insert_smul] at J
  exact J

#print axioms actual_matrix_entry_derivative
#print axioms actual_radial_marginal_derivative
end AdS5CFT4.SUSY.RadialDuhamel
