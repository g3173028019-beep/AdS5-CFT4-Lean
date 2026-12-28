import AdS5CFT4.Gauge.RNHelicalFrame
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Original Maxwell mixing at quadratic order is −E(∂t a h_r
−∂r a h_t); true product derivatives convert it to +E a K
plus the two explicit boundary work terms. The background
densitized electric field is constant on the AdS2 throat. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
theorem Maxwell_cross_boundary (E:ℝ)(a hT hR:ℝ→ℝ→ℝ)(t r av ar htR hrT:ℝ)
    (A:HasDerivAt (fun s=>a s r) av t)(B:HasDerivAt (a t) ar r)
    (C:HasDerivAt (fun s=>hR s r) htR t)(D:HasDerivAt (hT t) hrT r):
    -E*(av*hR t r-ar*hT t r)=
      E*a t r*(htR-hrT)-E*(deriv (fun s=>a s r*hR s r) t-
        deriv (fun s=>a t s*hT t s) r):=by
  rw [(A.fun_mul C).deriv,(B.fun_mul D).deriv]
  ring
end AdS5CFT4.Gauge.RNHelical
#print axioms AdS5CFT4.Gauge.RNHelical.Maxwell_cross_boundary
