import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! Actual light-cone ambient embedding of a radial copy of H³ in
R^{1,3}. The horospherical coordinate s gives metric ds²+e^{2s}(dy²+dz²).
This is independent of the earlier hyperbolic Euclidean black-hole frame.
Every tangent component comes from an actual differentiable path. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real
abbrev HAmbient:=Fin 4→ℝ
def hQuad (X:HAmbient):ℝ:=-X 0*X 1+(X 2)^2+(X 3)^2
def hEmbed (r s y z:ℝ):HAmbient:=
  ![r*exp s,r*(exp (-s)+exp s*(y^2+z^2)),r*exp s*y,r*exp s*z]
def hJet(r s y z dr ds dy dz:ℝ):HAmbient:=
  ![dr*exp s+r*exp s*ds,
    dr*(exp (-s)+exp s*(y^2+z^2))+r*(-exp (-s)*ds+exp s*ds*(y^2+z^2)+exp s*(2*y*dy+2*z*dz)),
    (dr*exp s+r*exp s*ds)*y+r*exp s*dy,
    (dr*exp s+r*exp s*ds)*z+r*exp s*dz]
theorem exp_pair (s:ℝ):exp s*exp (-s)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
theorem hyperbolic_point (r s y z:ℝ):hQuad (hEmbed r s y z)= -r^2:=by
  simp [hQuad,hEmbed]
  linear_combination -r^2*exp_pair s
theorem actual_h_jet {r s y z:ℝ→ℝ}{t dr ds dy dz:ℝ}
    (R:HasDerivAt r dr t)(S:HasDerivAt s ds t)(Y:HasDerivAt y dy t)(Z:HasDerivAt z dz t):
    HasDerivAt (fun u=>hEmbed (r u) (s u) (y u) (z u))
      (hJet (r t) (s t) (y t) (z t) dr ds dy dz) t:=by
  let A:=R.fun_mul S.exp
  let B:=A.fun_mul Y
  let C:=A.fun_mul Z
  let Q:=(Y.pow 2).fun_add (Z.pow 2)
  let D:=R.fun_mul ((S.neg.exp).fun_add (S.exp.fun_mul Q))
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [hEmbed,hJet,mul_assoc] using A
  · convert D using 1
    · ext v;simp [hEmbed]
    · simp [hJet,Pi.pow_apply] <;> ring_nf <;> simp
  · simpa [hEmbed,hJet,mul_assoc] using B
  · simpa [hEmbed,hJet,mul_assoc] using C
theorem actual_h_norm (r s y z dr ds dy dz:ℝ):
    hQuad (hJet r s y z dr ds dy dz)= -dr^2+r^2*(ds^2+(exp s)^2*(dy^2+dz^2)):=by
  simp [hQuad,hJet]
  linear_combination (r^2*ds^2-dr^2)*exp_pair s
theorem true_h_pullback {r s y z:ℝ→ℝ}{t dr ds dy dz:ℝ}
    (R:HasDerivAt r dr t)(S:HasDerivAt s ds t)(Y:HasDerivAt y dy t)(Z:HasDerivAt z dz t):
    hQuad (deriv (fun u=>hEmbed (r u) (s u) (y u) (z u)) t)=
      -dr^2+(r t)^2*(ds^2+(exp (s t))^2*(dy^2+dz^2)):=by
  rw [(actual_h_jet R S Y Z).deriv,actual_h_norm]
#print axioms actual_h_jet
#print axioms true_h_pullback
end AdS5CFT4.Gauge.Rindler
