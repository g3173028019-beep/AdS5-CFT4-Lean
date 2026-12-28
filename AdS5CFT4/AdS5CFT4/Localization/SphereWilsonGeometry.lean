import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic
/-! # Actual 1/8-BPS DGRT Wilson geometry for nested circles on a unit S²
Sources: Drukker–Giombi–Ricci–Trancanelli, arXiv:0707.2699;
Bassetto–Griguolo et al. arXiv:0804.4098. The scalar coupling is the
internal SO(3) vector x×dx, independent of the curve tangent's gauge
coupling. We derive the literal free four-dimensional gauge-minus-scalar
propagator in ℝ⁴ for these nested, nonintersecting spherical circles. The
supersymmetric localization theorem to 2d cHYM is not assumed proved.
-/
open Real Set
noncomputable section
namespace AdS5CFT4.Localization.SphereWilsonGeometry
abbrev V3:=Fin 3→ℝ
def dot(u v:V3):ℝ:=∑i,u i*v i
def cross(u v:V3):V3:=![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
def circle(a t:ℝ):V3:=![sin a*cos t,sin a*sin t,cos a]
def tangent(a t:ℝ):V3:=![-sin a*sin t,sin a*cos t,0]
theorem circle_derivative(a t:ℝ):HasDerivAt (circle a) (tangent a t) t:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · apply ((hasDerivAt_id' t).cos.const_mul (sin a)).congr_deriv
    simp [tangent] <;>ring
  · exact (Real.hasDerivAt_sin t).const_mul (sin a)
  · exact hasDerivAt_const t (cos a)
theorem unit(a t:ℝ):dot (circle a t) (circle a t)=1:=by
  simp [dot,circle,Fin.sum_univ_succ]
  linear_combination (sin a)^2*(sin_sq_add_cos_sq t)+(sin_sq_add_cos_sq a)
theorem tangent_norm(a t:ℝ):dot (tangent a t) (tangent a t)=(sin a)^2:=by
  simp [dot,tangent,Fin.sum_univ_succ]
  linear_combination (sin a)^2*(sin_sq_add_cos_sq t)
theorem ortho(a t:ℝ):dot (circle a t) (tangent a t)=0:=by
  simp [dot,circle,tangent,Fin.sum_univ_succ];ring
def scalar(a t:ℝ):V3:=cross (circle a t) (tangent a t)
theorem scalar_explicit(a t:ℝ):scalar a t= ![-cos a*sin a*cos t,-cos a*sin a*sin t,(sin a)^2]:=by
  ext i;fin_cases i <;> simp [scalar,cross,circle,tangent]
  · ring
  · ring
  · linear_combination (sin a)^2*(sin_sq_add_cos_sq t)
theorem scalar_norm(a t:ℝ):dot (scalar a t) (scalar a t)=(sin a)^2:=by
  rw [scalar_explicit]
  simp [dot,Fin.sum_univ_succ]
  linear_combination ((cos a)^2*(sin a)^2)*(sin_sq_add_cos_sq t)+(sin a)^2*(sin_sq_add_cos_sq a)
def A(a b:ℝ):ℝ:=1-cos a*cos b
def B(a b:ℝ):ℝ:=sin a*sin b
def distSq(a b t s:ℝ):ℝ:=dot (circle a t-circle b s) (circle a t-circle b s)
theorem actual_sep(a b t s:ℝ):distSq a b t s=2*(A a b-B a b*cos (t-s)):=by
  unfold distSq A B
  simp [dot,circle,Fin.sum_univ_succ,cos_sub]
  linear_combination (sin a)^2*(sin_sq_add_cos_sq t)+(sin b)^2*(sin_sq_add_cos_sq s)+
    (sin_sq_add_cos_sq a)+(sin_sq_add_cos_sq b)
theorem tangent_inner(a b t s:ℝ):dot (tangent a t) (tangent b s)=B a b*cos (t-s):=by
  simp [dot,tangent,Fin.sum_univ_succ,B,cos_sub];ring
theorem scalar_inner(a b t s:ℝ):dot (scalar a t) (scalar b s)=cos a*cos b*B a b*cos (t-s)+(B a b)^2:=by
  rw [scalar_explicit,scalar_explicit]
  simp [dot,Fin.sum_univ_succ,B,cos_sub];ring
theorem discriminant(a b:ℝ):(A a b)^2-(B a b)^2=(cos a-cos b)^2:=by
  unfold A B
  linear_combination -((sin b)^2)*(sin_sq_add_cos_sq a)-(sin_sq_add_cos_sq b)+((cos a)^2)*(sin_sq_add_cos_sq b)
theorem gap0 {a b:ℝ}(P:cos a≠cos b):0<A a b-B a b:=by
  have H:2*(A a b-B a b)=(sin a-sin b)^2+(cos a-cos b)^2:=by
    unfold A B
    linear_combination -(sin_sq_add_cos_sq a)-(sin_sq_add_cos_sq b)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr P),sq_nonneg (sin a-sin b)]
theorem cos_gap {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos a≠cos b)(u:ℝ):
    0<A a b-B a b*cos u:=by
  have B1:0<B a b:=mul_pos (sin_pos_of_pos_of_lt_pi A0.1 A0.2) (sin_pos_of_pos_of_lt_pi B0.1 B0.2)
  nlinarith only [gap0 H,mul_nonneg B1.le (sub_nonneg.mpr (cos_le_one u))]
-- The positive scalar-minus-gauge free-field contraction; g4²/(4π²)
-- and finite-color factor are restored in the independent comparison.
def kernel(a b t s:ℝ):ℝ:=(dot (scalar a t) (scalar b s)-dot (tangent a t) (tangent b s))/distSq a b t s
def reduced(a b u:ℝ):ℝ:=
  -(B a b)*cos u/2+(B a b)^2*(sin u)^2/(2*(A a b-B a b*cos u))
theorem kernel_actual {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos a≠cos b)(t s:ℝ):
    kernel a b t s=reduced a b (t-s):=by
  unfold kernel reduced
  rw [scalar_inner,tangent_inner,actual_sep]
  have P:=cos_gap A0 B0 H (t-s)
  field_simp [P.ne']
  unfold A
  linear_combination -(B a b)^2*(sin_sq_add_cos_sq (t-s))
#print axioms circle_derivative
#print axioms scalar_norm
#print axioms actual_sep
#print axioms discriminant
#print axioms kernel_actual
end AdS5CFT4.Localization.SphereWilsonGeometry
