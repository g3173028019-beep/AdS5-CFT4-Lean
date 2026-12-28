import AdS5CFT4.Moduli.CoulombBerryHolonomy
import Mathlib.Analysis.Calculus.Deriv.Prod
/-! The matrix transport equation is the actual real-time
differential of the rotated frame, via the finite rectangular
matrix product rule. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Real
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

theorem matrix_curve_mul {i j k:Type*}[Fintype i][Fintype j][Fintype k]
    {A:ℝ→Matrix i j ℂ}{B:ℝ→Matrix j k ℂ}
    {a:Matrix i j ℂ}{b:Matrix j k ℂ}{t:ℝ}
    (ha:HasDerivAt A a t)(hb:HasDerivAt B b t):
    HasDerivAt (fun x=>A x*B x) (a*B t+A t*b) t:=by
  have HA (r:i)(s:j):HasDerivAt (fun x=>A x r s) (a r s) t:=
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha r)) s
  have HB (r:j)(s:k):HasDerivAt (fun x=>B x r s) (b r s) t:=
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hb r)) s
  apply hasDerivAt_pi.mpr
  intro r
  apply hasDerivAt_pi.mpr
  intro s
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun l _=>(HA r l).mul (HB l s))

def rotatedFrame(n v:E6)(t:ℝ):Frame:=circleFrame n v t*transport (leftMaurer n v) t

theorem actual_rotated_derivative (n v:E6)(t:ℝ):
    HasDerivAt (rotatedFrame n v)
      (deriv (circleFrame n v) t*transport (leftMaurer n v) t+
        circleFrame n v t*deriv (transport (leftMaurer n v)) t) t:=by
  rw [(actual_frame_deriv n v t).deriv,(transport_deriv _ _).deriv]
  exact matrix_curve_mul (actual_frame_deriv n v t) (transport_deriv _ _)

theorem actual_horizontal {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(t:ℝ):
    (circleFrame n v t)ᴴ*deriv (rotatedFrame n v) t=0:=by
  rw [(actual_rotated_derivative n v t).deriv,actual_parallel_equation hn hv orth]

theorem actual_projected_derivative_zero {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)
    (orth:inner ℝ n v=0)(t:ℝ):
    plusProjector (massMap (circleDir n v t))*deriv (rotatedFrame n v) t=0:=by
  rw [←positive_projector (circle_norm hn hv orth t)]
  change (circleFrame n v t*(circleFrame n v t)ᴴ)*deriv (rotatedFrame n v) t=0
  rw [Matrix.mul_assoc,actual_horizontal hn hv orth,Matrix.mul_zero]

#print axioms actual_rotated_derivative
#print axioms actual_projected_derivative_zero
end AdS5CFT4.Moduli.YukawaWinding.Berry
