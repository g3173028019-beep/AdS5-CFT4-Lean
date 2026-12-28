import AdS5CFT4.Protected.CubicShortRaiseMeasure

/-! Actual center-subtracted raising differential and the equality
 of its measured matrix elements with the raw raising differential
 on a center-ground outgoing state. The original short trace has
 three actual flavor placements, giving exactly the factor 3 by
 cyclicity. Centered coordinates are not substituted by planar
 U(N) ones: the equality is a true measured adjoint statement. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Protected.WickReal.Frame (lift_X creation inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right actual_adjoint)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma center_creation_actual(e:Edge N)(F G:P N):
 Gaussian.inner (centerXi e*F) G=Gaussian.inner F (projectedGradient e G):=by
 unfold centerXi projectedGradient
 rw [←center_sum_rows,lift_X,creation,sum_mul,inner_sum_left]
 simp_rw [mul_assoc,inner_scalarL,real_center_row,actual_adjoint,←inner_scalarR,←inner_sum_right]

def centeredRaise(F:P N):P N:=∑i:Fin N,∑j:Fin N,∑k:Fin N,
 centerXi (j,i)*(centerXi (k,j)*pderiv (k,i) F)

lemma centered_two_creation(e f g:Edge N)(F G:P N)(hg:centerDeriv G=0):
 Gaussian.inner (centerXi e*(centerXi f*pderiv g F)) G=
 Gaussian.inner (pderiv g F) (pderiv f (pderiv e G)):=by
 rw [center_creation_actual,projected_gradient_ground e G hg,
  center_creation_actual,projected_gradient_ground f (pderiv e G) (ground_pderiv e G hg)]

theorem actual_centered_raise_matrix(F G:P N)(hg:centerDeriv G=0):
 Gaussian.inner (centeredRaise F) G=Gaussian.inner (rawRaise F) G:=by
 unfold centeredRaise rawRaise
 simp_rw [inner_sum_left,centered_two_creation _ _ _ F G hg,actual_adjoint]

theorem measured_centered_raising(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 cubicRaise F G=3*Gaussian.inner (centeredRaise F) G:=by
 rw [actual_centered_raise_matrix F G hg,measured_raising F G hf hg]

lemma three_literal_placements(A B:Mat N):
 Matrix.trace (A^2*B)+Matrix.trace (A*B*A)+Matrix.trace (B*A^2)=3*Matrix.trace (A^2*B):=by
 have H:Matrix.trace (A*B*A)=Matrix.trace (A^2*B):=by
  rw [Matrix.trace_mul_comm (A*B) A,←Matrix.mul_assoc,pow_two]
 rw [H,Matrix.trace_mul_comm B (A^2)]
 ring

#print axioms actual_centered_raise_matrix
#print axioms measured_centered_raising
#print axioms three_literal_placements
end AdS5CFT4.Protected.OneBridge
