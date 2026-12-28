import AdS5CFT4.Perturbative.TwistTwoGaugeTwoLoop
import AdS5CFT4.Perturbative.BESCuspWeakTwo
/-! # Direct agreement with the independent BES small-coupling bound
The gauge large-spin coefficient just computed from the literal two-loop
harmonic sums is the same polynomial that the separately controlled
BES Fredholm solution approximates in its weighted contraction regime.
This is a two-coefficient comparison, not a proof of exact gauge/BES
spectral equivalence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open AdS5CFT4.Perturbative.BES.Cusp
theorem actual_gauge_BES_agreement(g:ℝ)(H:contraction g (fullKernel g)<1):
    |cusp g H-scalingThroughTwo g|≤
      64*g^4*(g^2*moment 3/2+g^4*(moment 2)^2/2+
        contraction g (fullKernel g)*((fullKernel g).cap/(1-contraction g (fullKernel g)))*moment 1/2):=by
  rw [(scaling_virtual_pair g).1]
  exact actual_two_loop g H
end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.actual_gauge_BES_agreement
