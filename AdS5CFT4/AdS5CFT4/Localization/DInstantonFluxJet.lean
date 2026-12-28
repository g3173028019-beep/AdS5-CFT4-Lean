import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! # Directional scalar flux on the conformally flat ten-dimensional chart
The chart metric is g=L²/s times the identity, s=|y|². At L=1 the
volume-weighted contravariant scalar gradient is s⁻⁴ ∂f. Differentiate
this actual expression before taking its trace; mixed s,q gradients cancel.
Here q is the squared *ten*-dimensional distance to the source. -/
noncomputable section
namespace AdS5CFT4.Localization.DInstantonFluxJet
def f (s q:ℝ):=s^2/q^4
def flux (s q A B:ℝ):=2*A/(s^3*q^4)-4*B/(s^2*q^5)
def traceTerm (s q A B w:ℝ):= -6*A^2/(s^4*q^4)+4*w/(s^3*q^4)+20*B^2/(s^2*q^6)-8/(s^2*q^5)
theorem first {s q:ℝ→ℝ} {A B x:ℝ} (hs:HasDerivAt s A x) (hq:HasDerivAt q B x)
    (Q:q x≠0) : HasDerivAt (fun t ↦f (s t) (q t))
      (2*s x*A/q x^4-4*s x^2*B/q x^5) x := by
  apply ((hs.pow 2).div (hq.pow 4) (pow_ne_zero _ Q)).congr_deriv
  norm_num <;>field_simp [Q] <;>ring
theorem first_flux {s q A B:ℝ} (hs:s≠0) (hq:q≠0) :
    (2*s*A/q^4-4*s^2*B/q^5)/s^4=flux s q A B := by
  unfold flux;field_simp [hs,hq] <;>ring
theorem variation {s q a b:ℝ→ℝ} {x w:ℝ} (hs:HasDerivAt s (a x) x) (hq:HasDerivAt q (b x) x)
    (ha:HasDerivAt a (2*w) x) (hb:HasDerivAt b 2 x) (S:s x≠0) (Q:q x≠0):
    HasDerivAt (fun t ↦flux (s t) (q t) (a t) (b t)) (traceTerm (s x) (q x) (a x) (b x) w) x := by
  apply (((ha.const_mul 2).div ((hs.pow 3).mul (hq.pow 4)) (by change s x^3*q x^4≠0;exact mul_ne_zero (pow_ne_zero 3 S) (pow_ne_zero 4 Q))).sub
    ((hb.const_mul 4).div ((hs.pow 2).mul (hq.pow 5)) (by change s x^2*q x^5≠0;exact mul_ne_zero (pow_ne_zero 2 S) (pow_ne_zero 5 Q)))).congr_deriv
  unfold traceTerm;norm_num <;>field_simp [S,Q] <;>ring
#print axioms variation
end AdS5CFT4.Localization.DInstantonFluxJet

