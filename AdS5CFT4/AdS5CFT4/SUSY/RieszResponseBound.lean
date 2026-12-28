import AdS5CFT4.SUSY.RieszUniformContour
/-! Uniform finite response estimates on the same physical circle.
The first derivative of the cluster projector will follow from this
exact mixed-contour remainder bound, not differentiation under an
assumed analytic integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_projector_lipschitz(A H:Mat J)(c:ℂ)(r M:ℝ)(hr:0≤r)(hM:0≤M)
    (GA:contourFree A c r)(GH:contourFree H c r)
    (BA:∀z∈sphere c r,‖resolvent A z‖≤M)
    (BH:∀z∈sphere c r,‖resolvent H z‖≤M):
    ‖projector A c r-projector H c r‖≤r*(M*‖A-H‖*M):=by
  rw [actual_difference A H c r hr GA GH]
  exact actual_response_bound A (A-H) H c r M M hr BA BH hM hM

private theorem triple_norm_bound(X Y Z:Mat J)(a b d:ℝ)
    (hx:‖X‖≤a)(hy:‖Y‖≤b)(hz:‖Z‖≤d):
    ‖X*Y*Z‖≤a*b*d:=by
  have A:0≤a:=(norm_nonneg X).trans hx
  have B:0≤b:=(norm_nonneg Y).trans hy
  calc
    _≤‖X*Y‖*‖Z‖:=norm_mul_le _ _
    _≤(‖X‖*‖Y‖)*‖Z‖:=by gcongr;exact norm_mul_le _ _
    _≤_:=by gcongr <;> positivity

lemma actual_resolvent_difference_bound(A H:Mat J)(z:ℂ)(M:ℝ)
    (GA:IsUnit (shift A z).det)(GH:IsUnit (shift H z).det)
    (BA:‖resolvent A z‖≤M)(BH:‖resolvent H z‖≤M):
    ‖resolvent A z-resolvent H z‖≤M*‖A-H‖*M:=by
  rw [literal_resolvent_difference z GA GH]
  exact triple_norm_bound _ _ _ M ‖A-H‖ M BA le_rfl BH

theorem actual_response_remainder(A H B D:Mat J)(c:ℂ)(r M:ℝ)(hr:0≤r)
    (GA:contourFree A c r)(GH:contourFree H c r)
    (BA:∀z∈sphere c r,‖resolvent A z‖≤M)
    (BH:∀z∈sphere c r,‖resolvent H z‖≤M):
    ‖response A B H c r-response H D H c r‖≤
      r*(M*‖B-D‖*M+(M*‖A-H‖*M)*‖D‖*M):=by
  unfold response normalizer
  rw [←smul_sub,←circleIntegral.integral_sub
    (response_integrable A B H c r hr GA GH) (response_integrable H D H c r hr GH GH)]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr
  intro z hz
  have E:resolvent A z*B*resolvent H z-resolvent H z*D*resolvent H z=
      resolvent A z*(B-D)*resolvent H z+
        (resolvent A z-resolvent H z)*D*resolvent H z:=by noncomm_ring
  rw [E]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact triple_norm_bound _ _ _ M ‖B-D‖ M (BA z hz) le_rfl (BH z hz)
  · exact triple_norm_bound _ _ _ (M*‖A-H‖*M) ‖D‖ M
      (actual_resolvent_difference_bound A H z M
        (isUnit_iff_ne_zero.mpr (GA z hz)) (isUnit_iff_ne_zero.mpr (GH z hz))
        (BA z hz) (BH z hz)) le_rfl (BH z hz)

#print axioms actual_projector_lipschitz
#print axioms actual_response_remainder
end AdS5CFT4.SUSY.Riesz
