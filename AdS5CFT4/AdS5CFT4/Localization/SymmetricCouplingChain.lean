import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
/-! # Charge/coupling differentiation at fixed quantized rank
This elementary chain rule is isolated from the finite multiset and
measure reduction, allowing the physical response proof to keep its
large source integral opaque during elaboration. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.SymmetricCouplingChain
theorem scaled_sqrt {f:ℝ→ℝ}{d n a b:ℝ}(D:HasDerivAt f d (a*b))(B:0<b):
    HasDerivAt (fun lam ↦n*f (a*sqrt lam))
      (n*d*(a/(2*b))) (b^2):=by
  have S:HasDerivAt sqrt (1/(2*b)) (b^2):=by
    apply (((hasDerivAt_id' (b^2)).sqrt (sq_pos_of_pos B).ne')).congr_deriv
    rw [sqrt_sq B.le]
  have T:HasDerivAt (fun lam ↦a*sqrt lam) (a/(2*b)) (b^2):=by
    exact (S.const_mul a).congr_deriv (by ring)
  have R:HasDerivAt (fun x ↦n*f x) (n*d) (a*sqrt (b^2)):=by
    rw [sqrt_sq B.le]
    exact D.const_mul n
  exact R.comp (b^2) T
#print axioms scaled_sqrt
end AdS5CFT4.Localization.SymmetricCouplingChain
