import AdS5CFT4.Protected.ShadowRieszConvolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Actual gauge-fixed genus-zero closed-string four-point world-sheet
integral, with the standard geometric area on the complex plane.
The reduced scalar Koba–Nielsen factor is the string scattering
input; the Gamma ratio is instead a derived integral on its region
of convergence. Reuse the dimension-independent, measured
Schwinger/Feynman parameter and Gaussian convolution, not a
lower-dimensional gravity scattering formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Real MeasureTheory
open AdS5CFT4.Protected.Witten (E)
open AdS5CFT4.Protected.Shadow

def plane : ℂ ≃ᵐ E 2 := Complex.orthonormalBasisOneI.measurableEquiv
theorem plane_preserves : MeasurePreserving plane volume volume :=
  Complex.orthonormalBasisOneI.measurePreserving_measurableEquiv
theorem plane_dist(z w:ℂ):dist (plane z) (plane w)=dist z w :=
  Complex.orthonormalBasisOneI.repr.isometry.dist_eq z w

def knKernel(a b:ℝ)(z:ℂ):ℝ:=(‖z‖^2)^(a-1)*(‖z-1‖^2)^(b-1)
def knIntegral(a b:ℝ):ℝ:=∫z:ℂ,knKernel a b z

theorem plane_kernel(a b:ℝ)(z:ℂ):
    knKernel a b z=pairRiesz (1-a) (1-b) (plane 0) (plane 1) (plane z):=by
  unfold knKernel pairRiesz riesz
  rw [plane_dist,plane_dist,dist_zero_right,dist_eq_norm]
  rw [show -(1-a)=a-1 by ring,show -(1-b)=b-1 by ring]

theorem kn_absolute(a b:ℝ)(ha:0<a)(hb:0<b)(hs:a+b<1):
    Integrable (knKernel a b):=by
  have H:=pairRiesz_L1 (n:=2) (1-a) (1-b)
    (by linarith) (by linarith) (by norm_num;linarith) (by norm_num;linarith)
    (by norm_num;linarith) (plane 0) (plane 1)
    (fun h=>zero_ne_one (plane.injective h))
  simpa only [Function.comp_def,←plane_kernel] using plane_preserves.integrable_comp_of_integrable H

theorem kn_gamma(a b:ℝ)(ha:0<a)(hb:0<b)(hs:a+b<1):
    knIntegral a b=π*Gamma a*Gamma b*Gamma (1-a-b)/
      (Gamma (1-a)*Gamma (1-b)*Gamma (a+b)):=by
  unfold knIntegral
  simp_rw [plane_kernel]
  rw [plane_preserves.integral_comp',actual_riesz_convolution (1-a) (1-b)
    (by linarith) (by linarith) (by norm_num;linarith) (by norm_num;linarith)
    (by norm_num;linarith) (plane 0) (plane 1) (fun h=>zero_ne_one (plane.injective h))]
  rw [plane_dist,dist_comm (0:ℂ),dist_zero_right,norm_one,Real.one_rpow,mul_one,
    coeff_gamma (n:=2) (1-a) (1-b) (by linarith) (by linarith)
      (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith)]
  norm_num [excess]
  rw [show 1-a+(1-b)-1=1-a-b by ring,
    show 2-(1-a)-(1-b)=a+b by ring]
  ring
#print axioms plane_preserves
#print axioms kn_absolute
#print axioms kn_gamma
end AdS5CFT4.Perturbative.Sphere
