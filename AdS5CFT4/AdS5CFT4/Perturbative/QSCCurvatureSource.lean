import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! J=2 curvature function, Gromov--Levkovich-Maslyuk--Sizov--Valatka
arXiv:1402.0871 Eq.(4.46). Literal six-term rational bracket.
The QSC derivation of the quoted NLO integral is physical input.
Here the original Zhukovsky contour Jacobians genuinely remove
the apparent endpoint poles, without deforming the contour
through any singularity or postulating a finite result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Complex

-- i,j are I1,I3; a,b are sh_minus(x),sh_minus(y).
def rawBracket(i j a b x y:ℂ):ℂ:=
  8*i^2*(i+j)*(x^3-(x^2+1)*y)/((x^3-x)*y^2)+
  8*a*b*(x^2*y^2-1)*(i*(x^4*y^2+1)-j*x^2*(y^2+1))/(x^2*(x^2-1)*y^2)-
  4*b^2*x^2*(y^4-1)*(i*(2*x^2-1)-j)/((x^2-1)*y^2)+
  8*i^2*b*x*(2*(x^3-x)*(y^3+y)-2*x^2*(y^4+y^2+1)+y^4+4*y^2+1)/((x^2-1)*y^2)-
  8*(i-j)*i*b*x*(x-y)*(x*y-1)/((x^2-1)*y)-
  4*(i-j)*a^2*(x^2+1)*y^2/(x^2-1)

-- Use du_x = g(1−x⁻²) dx; dx=i x dθ.
-- These are the six actual regularized Laurent polynomials.
def P1(i j x y:ℂ):ℂ:=8*i^2*(i+j)*(x^3-(x^2+1)*y)*(y^2-1)/(x^2*y^3)
def P2(i j a b x y:ℂ):ℂ:=
  8*a*b*(x^2*y^2-1)*(i*(x^4*y^2+1)-j*x^2*(y^2+1))*(y^2-1)/(x^3*y^3)
def P3(i j b x y:ℂ):ℂ:=
  -4*b^2*x*(y^4-1)*(i*(2*x^2-1)-j)*(y^2-1)/y^3
def P4(i b x y:ℂ):ℂ:=
  8*i^2*b*(2*(x^3-x)*(y^3+y)-2*x^2*(y^4+y^2+1)+y^4+4*y^2+1)*(y^2-1)/y^3
def P5(i j b x y:ℂ):ℂ:=
  -8*(i-j)*i*b*(x-y)*(x*y-1)*(y^2-1)/y^2
def P6(i j a x y:ℂ):ℂ:=
  -4*(i-j)*a^2*(x^2+1)*y*(y^2-1)/x
def regular(i j a b x y:ℂ):ℂ:=
  P1 i j x y+P2 i j a b x y+P3 i j b x y+P4 i b x y+P5 i j b x y+P6 i j a x y

theorem actual_jacobian_cancel(i j a b x y:ℂ)(X:x≠0)(Y:y≠0)(N:x^2≠1):
    (x-x⁻¹)*(y-y⁻¹)*rawBracket i j a b x y=regular i j a b x y:=by
  have A:x^2-1≠0:=sub_ne_zero.mpr N
  have B:x^3-x≠0:=by
    rw [show x^3-x=x*(x^2-1) by ring]
    exact mul_ne_zero X A
  unfold rawBracket regular P1 P2 P3 P4 P5 P6
  field_simp [X,Y,A,B]
  <;> ring

theorem actual_homogeneous_scale(i j a b d x y:ℂ)(D:d≠0):
    regular (i/d) (j/d) (a/d) (b/d) x y=regular i j a b x y/d^3:=by
  unfold regular P1 P2 P3 P4 P5 P6
  ring

-- The genuine path coordinate whose derivative yields the contour measure.
def rapidity(g:ℝ)(z:ℂ):ℂ:=(g:ℂ)*(z+z⁻¹)
theorem rapidity_deriv(g:ℝ)(z:ℂ)(Z:z≠0):
    HasDerivAt (rapidity g) ((g:ℂ)*(1-z⁻¹^2)) z:=by
  unfold rapidity
  have A:HasDerivAt (fun w:ℂ=>w+w⁻¹) (1+ -(z^2)⁻¹) z:=HasDerivAt.add (hasDerivAt_id z) (hasDerivAt_inv Z)
  convert A.const_mul (g:ℂ) using 1
  simp only [inv_pow,sub_eq_add_neg]

theorem tangent_jacobian(g:ℝ)(z:ℂ)(Z:z≠0):
    ((g:ℂ)*(1-z⁻¹^2))*z=(g:ℂ)*(z-z⁻¹):=by
  field_simp [Z]
  <;> ring

#print axioms actual_jacobian_cancel
#print axioms actual_homogeneous_scale
#print axioms rapidity_deriv
end AdS5CFT4.Perturbative.QSC.Curvature
