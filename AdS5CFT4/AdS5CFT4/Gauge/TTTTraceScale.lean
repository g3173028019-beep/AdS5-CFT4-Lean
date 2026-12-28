import AdS5CFT4.Gauge.TTTTraceWard
/-! Constant-Weyl limit of the same physical trace contact:
opposite momenta (same axis) have nonzero Riemann pair and
vanishing Euler mixed coefficient. The true anomaly then equals
the actual logarithmic scale derivative of the normalized K₂
two-point response. This is independent of the orthogonal
momenta curvature cancellation used for the local test. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix AdS5CFT4.Protected.BoundaryTT
open Real
open scoped BigOperators

set_option maxHeartbeats 550000 in
theorem same_axis_riem_pair(p u v:ℝ):riemPair (pHess p u) (pHess p v)=2*p^4*u*v:=by
  unfold riemPair pHess
  norm_num [riem1,gammaPart0,lowerGamma,hess,grad,block,Fin.sum_univ_four]
  ring
theorem same_axis_ric_pair(p u v:ℝ):ricPair (pHess p u) (pHess p v)=p^4*u*v/2:=by
  unfold ricPair pHess
  simp_rw [actual_ricci_first_block]
  norm_num [ricciFirstBlock,Matrix.diagonal_apply,Fin.sum_univ_four]
  ring
theorem actual_opposite_invariants(p u v:ℝ):
    weylMixed (pHess p u) (pHess p v)=2*p^4*u*v ∧ eulerMixed (pHess p u) (pHess p v)=0:=by
  have A:trace0 (pHess p u)=0:=(two_tt_trace_zero p 0 u 0).1
  have B:trace0 (pHess p v)=0:=(two_tt_trace_zero p 0 v 0).1
  unfold weylMixed eulerMixed
  rw [same_axis_riem_pair,same_axis_ric_pair,A,B]
  constructor <;> ring

def oppositeTrace(a c p u v:ℝ):ℝ:=
    (c*weylMixed (pHess p u) (pHess p v)-a*eulerMixed (pHess p u) (pHess p v))/(16*π^2)

theorem actual_opposite_trace(L G p u v:ℝ):
    oppositeTrace (einsteinCentral L G) (einsteinCentral L G) p u v=
      cTT L G*p^4*u*v:=by
  obtain ⟨H,E⟩:=actual_opposite_invariants p u v
  unfold oppositeTrace
  rw [H,E]
  unfold einsteinCentral cTT κ
  field_simp [pi_ne_zero]
  <;>ring
theorem matched_true_trace_scale {p μ:ℝ}(hp:0<p)(hμ:0<μ)(L G u v:ℝ):
    HasDerivAt (fun t:ℝ=>cTT L G*p^4*log (p/(μ*exp (-t)))*u*v)
      (oppositeTrace (einsteinCentral L G) (einsteinCentral L G) p u v) 0:=by
  rw [actual_opposite_trace]
  exact (((actual_scaleResponse_jet hp hμ L G).mul_const u).mul_const v)
#print axioms actual_opposite_invariants
#print axioms matched_true_trace_scale
end AdS5CFT4.Gauge.TTTWard
