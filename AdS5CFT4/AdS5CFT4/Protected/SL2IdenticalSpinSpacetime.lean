import AdS5CFT4.Protected.SL2IdenticalSpinWick
import AdS5CFT4.Protected.KonishiProtectedColorVertex
import AdS5CFT4.Protected.QuarticOffDiagonalHessian

/-! Actual arbitrary-charge three-point with the R-charge-two
identical-scalar even-spin primary. In the genuine centered quadratic
trace derivative there are two marked leg choices, each producing
the same center coordinate. The independently measured p,p color
join supplies the long-state Gram. Each orientation carries its own
true separated inverse-Q derivative binomial sum; the p−2 extra
spectator propagators are included explicitly. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Identical
open HighSpin MvPolynomial Finset Complex RoundFive OneBridge ThreeEdgeAngular KonishiVertex
open AdS5CFT4.Gauge
open AdS5CFT4.Protected.TraceSplit (centerDeriv tr)
open scoped Classical ComplexConjugate
variable {N:ℕ}

/-- The derivative of the original centered quadratic has two
identical marked entries. This is a derivative of literal matrix
trace, not an abstract factor of two for an assumed Wick pairing. -/
lemma marked_trace(hN:0<N)(i j:Fin N):
 pderiv (i,j) (tTrace N 2)=centerXi (j,i)+centerXi (j,i):=by
 rw [quadratic_derivative hN,trace_center_X]
 unfold deltaPoly
 by_cases h:i=j <;> simp [h,eq_comm] <;>ring

lemma actual_spin_short_color(hN:0<N){p:ℕ}(F G:Col N)(h:F.IsHomogeneous p)(c:centerDeriv F=0)(w a b:Six):
 physicalThree w a b 1 (tTrace N 2) F G=
 2*(p:ℂ)*scalar w b*scalar a w*(scalar a b)^(p-1)*Gaussian.inner F G:=by
 rw [all_three_flavor _ _ _ _ _ _ _ 2 p (homogeneous_tTrace N 2) h,actual_quadratic_color hN F G c h]
 norm_num
 ring

lemma even_triangle_swap(m:ℕ)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ q:ℂ):
 singleTriangle t₂ t₁ h₂ h₁ x₂ x₁ κ q (2*m)=singleTriangle t₁ t₂ h₁ h₂ x₁ x₂ κ q (2*m):=by
 rw [actual_chiral_triangle,actual_chiral_triangle]
 have E:(sourceFactor t₁ x₁-sourceFactor t₂ x₂)^(2*m)=(sourceFactor t₂ x₂-sourceFactor t₁ x₁)^(2*m):=by
  calc _=(((-1:ℂ)*(sourceFactor t₂ x₂-sourceFactor t₁ x₁)))^(2*m):=by congr 1;ring
       _=_:=by rw [mul_pow,show (-1:ℂ)^(2*m)=1 by rw [pow_mul];norm_num,one_mul]
 rw [E,mul_comm (distanceQ t₂ x₂) (distanceQ t₁ x₁)]

def actualSpinOPE(p m:ℕ)(F G:Col N)(w a b:Six)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)
 (x₁ x₂:Point)(κ q:ℂ):ℂ:=
 (physicalThree w a b 1 (tTrace N 2) F G/2)*(κ/q)^(p-2)*
 (I^(2*m))*(singleTriangle t₁ t₂ h₁ h₂ x₁ x₂ κ q (2*m)+singleTriangle t₂ t₁ h₂ h₁ x₂ x₁ κ q (2*m))

theorem actual_spin_threepoint(hN:0<N){p:ℕ}(F G:Col N)(h:F.IsHomogeneous p)(c:centerDeriv F=0)
 (w a b:Six)(m:ℕ)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ q:ℂ):
 actualSpinOPE p m F G w a b t₁ t₂ h₁ h₂ x₁ x₂ κ q=
 (2*(p:ℂ)*scalar w b*scalar a w*(scalar a b)^(p-1)*Gaussian.inner F G)*
 (κ/q)^(p-2)*I^(2*m)*
 (κ^3*(-2:ℂ)^(2*m)*((2*m).factorial:ℂ)*(sourceFactor t₂ x₂-sourceFactor t₁ x₁)^(2*m)/
 (distanceQ t₁ x₁*distanceQ t₂ x₂*q)):=by
 unfold actualSpinOPE
 rw [even_triangle_swap m t₁ t₂ h₁ h₂ x₁ x₂ κ q,actual_spin_short_color hN F G h c,actual_chiral_triangle]
 ring

#print axioms marked_trace
#print axioms actual_spin_short_color
#print axioms actual_spin_threepoint
end AdS5CFT4.Protected.HighSpin.Identical
