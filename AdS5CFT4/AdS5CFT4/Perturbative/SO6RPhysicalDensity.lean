import AdS5CFT4.Perturbative.SO6RLogDensity
import AdS5CFT4.Perturbative.SO6FlavourKernel
/-! # Connect the actual rational vector R to the previous gauge-sector density.
The normalization is λ/(16π²) times this unscaled operator as already
derived from the independent six-flavour one-loop gauge vertex and
protected primary physical input. The R-matrix supplies the integrable
local operator, not those loop integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6R
open Matrix
set_option backward.isDefEq.respectTransparency false
theorem density_dictionary (f:SO6.State) (a b:F):
    SO6.density f a b=
      3*f a b-R 0 (rDerivative f) a b/2:=by
  have E:=actual_logarithmic_unscaled (f:Pair ℂ) a b
  rw [E]
  unfold SO6.density SO6.sing traceOp tr
  by_cases H:a=b
  · simp [H,Matrix.one_apply,Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]
  · simp [H,Matrix.one_apply,Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.density_dictionary
