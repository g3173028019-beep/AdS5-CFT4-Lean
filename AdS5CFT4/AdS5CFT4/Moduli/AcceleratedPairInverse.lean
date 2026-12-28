import AdS5CFT4.Moduli.AcceleratedPairEuler
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! True inverse density factor needed by the original NG equations,
rather than replacing the induced metric by an independent worldsheet
metric. The verified determinant and coordinate solution suffice. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Matrix
theorem induced_true_inverse{L b τ σ:ℝ}(hL:0<L)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 (gram L b τ σ)⁻¹=!![-(cos σ)^2/L^2,0;0,(cos σ)^2/L^2]:=by
 apply Matrix.inv_eq_left_inv
 rw [actual_induced L b τ σ hb hτ hσ]
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
 field_simp [hL.ne',(cos_patch hσ).ne']
theorem true_NG_density_inverse{L b τ σ:ℝ}(hL:0<L)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 sqrt (-(gram L b τ σ).det) • (gram L b τ σ)⁻¹=!![-1,0;0,1]:=by
 rw [actual_area L b τ σ hb hτ hσ,induced_true_inverse hL hb hτ hσ]
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [Matrix.smul_apply,smul_eq_mul] <;>
 field_simp [hL.ne',(cos_patch hσ).ne']
#print axioms true_NG_density_inverse
end AdS5CFT4.Moduli.AcceleratedPair
