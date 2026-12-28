import AdS5CFT4.Gauge.SphereShapeHessian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The spherical perturbation h(z)Y(Ω). Angular harmonics are
normalized by ∫Y²=1 and ∫|∇Y|²=λ, λ=ℓ(ℓ+1) in the physical
unit-S² eigenbasis; these angular eigenfunction/measure identities
are explicit inputs to the radial reduction, not a restriction to
a guessed radial equation. The remaining local coefficient is the
actual second derivative (twice the quadratic Taylor term). -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter MeasureTheory
open scoped Topology

def projectedHessian(Λ z y d:ℝ):ℝ:=
  (2*y^2/b z-4*b z*z*y*d+(b z)^5*d^2+b z*Λ*y^2)/z^3
def p(z:ℝ):ℝ:=(b z)^5/z^3
def q(Λ z:ℝ):ℝ:=(Λ-2)*b z/z^3
def energy(Λ z y d:ℝ):ℝ:=p z*d^2+q Λ z*y^2
def endpointWork(z y:ℝ):ℝ:= -2*b z*y^2/z^2
theorem original_projected {α:Type*}[MeasurableSpace α] {μ:Measure α}
    (Y R S:α→ℝ)(iY:Integrable (fun a=>Y a^2) μ)
    (iR:Integrable (fun a=>R a^2) μ)(iS:Integrable (fun a=>S a^2) μ)
    (unit:(∫a,Y a^2 ∂μ)=1)(ang:(∫a,R a^2+S a^2 ∂μ)=Λ)
    (z h d:ℝ):
    (∫a,(2*(h*Y a)^2/b z-4*b z*z*(h*Y a)*(d*Y a)+
       (b z)^5*(d*Y a)^2+b z*((h*R a)^2+(h*S a)^2))/z^3 ∂μ)=
      projectedHessian Λ z h d:=by
  let C:ℝ:=(2*h^2/b z-4*b z*z*h*d+(b z)^5*d^2)/z^3
  let D:ℝ:=b z*h^2/z^3
  have E:(fun a=>(2*(h*Y a)^2/b z-4*b z*z*(h*Y a)*(d*Y a)+
       (b z)^5*(d*Y a)^2+b z*((h*R a)^2+(h*S a)^2))/z^3)=
      fun a=>C*(Y a)^2+D*((R a)^2+(S a)^2):=by
    funext a;dsimp [C,D];ring
  have J:Integrable (fun a=>R a^2+S a^2) μ:=iR.add iS
  rw [E,integral_add (iY.const_mul C) (J.const_mul D)]
  rw [integral_const_mul,integral_const_mul,unit,ang]
  unfold projectedHessian
  dsimp [C,D]
  ring

lemma p_jet {z:ℝ}(hz:0<z)(ht:z<1):
    HasDerivAt p (-5*(b z)^3/z^2-3*(b z)^5/z^4) z:=by
  unfold p
  apply (((b_jet hz ht).pow 5).div (hasDerivAt_pow 3 z) (pow_ne_zero _ hz.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hz.ne',(b_pos hz ht).ne']
  ring
theorem boundary_reduction {z Λ:ℝ}(hz:0<z)(ht:z<1){h:ℝ→ℝ}{d:ℝ}(hh:HasDerivAt h d z):
    HasDerivAt (fun s=>endpointWork s (h s))
      (projectedHessian Λ z (h z) d-energy Λ z (h z) d) z:=by
  unfold endpointWork
  have H:=(((b_jet hz ht).const_mul (-2)).mul (hh.pow 2)).div (hasDerivAt_pow 2 z) (pow_ne_zero _ hz.ne')
  apply H.congr_deriv
  unfold projectedHessian energy p q
  simp only [Pi.pow_apply,Pi.mul_apply]
  field_simp [hz.ne',(b_pos hz ht).ne']
  have B:=b_square hz ht
  linear_combination 2*z*(h z)^2*B

/-- The actual local radial first variation and its EL derivative.
For a profile h, a test s, the derivative of the bilinear
work p h' s gives the original reduced Hessian bilinear up to
the Jacobi residual. No boundary source condition is presumed. -/
def residual(Λ z h d dd:ℝ):ℝ:=
  p z*dd+(-5*(b z)^3/z^2-3*(b z)^5/z^4)*d-q Λ z*h
theorem variational_work {z Λ:ℝ}(hz:0<z)(ht:z<1){h d test:ℝ→ℝ}
    {dd e:ℝ}(hd:HasDerivAt d dd z)(he:HasDerivAt test e z):
    HasDerivAt (fun s=>p s*d s*test s)
      (p z*d z*e+q Λ z*h z*test z+residual Λ z (h z) (d z) dd*test z) z:=by
  apply (((p_jet hz ht).mul hd).mul he).congr_deriv
  unfold residual
  simp only [Pi.mul_apply]
  ring
theorem actual_on_shell_work {z Λ:ℝ}(hz:0<z)(ht:z<1){h d:ℝ→ℝ}
    {dd:ℝ}(hh:HasDerivAt h (d z) z)(hd:HasDerivAt d dd z)
    (J:residual Λ z (h z) (d z) dd=0):
    HasDerivAt (fun s=>p s*d s*h s) (energy Λ z (h z) (d z)) z:=by
  have H:=variational_work (Λ:=Λ) (h:=h) hz ht hd hh
  rw [J,zero_mul,add_zero] at H
  apply H.congr_deriv
  unfold energy
  ring

/-- Coordinate form of the actual reduced spherical Jacobi equation:
t=1−z², h=g(t). This keeps the dependence of the angular Laplacian
eigenvalue, rather than inserting the Mezei spectrum by hand. -/
theorem actual_t_residual {z Λ:ℝ}(hz:0<z)(ht:z<1)(g gD gDD:ℝ):
    residual Λ z g (-2*z*gD) (4*z^2*gDD-2*gD)=
      b z/z^3*(4*(1-z^2)^2*z^2*gDD+
        (10*(1-z^2)-6*(1-z^2)^2)*gD-(Λ-2)*g):=by
  unfold residual p q
  have B:=b_square hz ht
  field_simp [hz.ne']
  ring_nf
  -- retain the true b^2=1−z^2 identity before polynomial reduction
  simp only [show (b z)^5=b z*(b z^2)^2 by ring,
    show (b z)^3=b z*b z^2 by ring,B]
  ring

#print axioms original_projected
#print axioms boundary_reduction
#print axioms variational_work
#print axioms actual_t_residual
end AdS5CFT4.Gauge.SphereShape
