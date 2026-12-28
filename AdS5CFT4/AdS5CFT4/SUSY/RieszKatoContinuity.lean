import AdS5CFT4.SUSY.RieszKatoGenerator
/-! The actual single-contour tangent remains continuous when the physical
Hamiltonian and its first marginal jet are continuous. Both resolvent legs
vary; the bound is independent of all internal cluster gaps. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

private lemma norm_three(X Y Z:Mat J)(a b d:ℝ)
    (hx:‖X‖≤a)(hy:‖Y‖≤b)(hz:‖Z‖≤d):‖X*Y*Z‖≤a*b*d:=by
  have ha:0≤a:=(norm_nonneg X).trans hx
  have hb:0≤b:=(norm_nonneg Y).trans hy
  calc
    _≤‖X*Y‖*‖Z‖:=norm_mul_le _ _
    _≤(‖X‖*‖Y‖)*‖Z‖:=by gcongr;exact norm_mul_le _ _
    _≤_:=by gcongr <;> positivity

theorem actual_kato_response_variation(A H B D:Mat J)(c:ℂ)(r M:ℝ)(hr:0≤r)
    (GA:contourFree A c r)(GH:contourFree H c r)
    (BA:∀z∈sphere c r,‖resolvent A z‖≤M)
    (BH:∀z∈sphere c r,‖resolvent H z‖≤M):
    ‖response A B A c r-response H D H c r‖≤
      r*(M*‖B-D‖*M+(M*‖A-H‖*M)*‖D‖*M+M*‖D‖*(M*‖A-H‖*M)):=by
  unfold response normalizer
  rw [←smul_sub,←circleIntegral.integral_sub
    (response_integrable A B A c r hr GA GA) (response_integrable H D H c r hr GH GH)]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr
  intro z hz
  have E:resolvent A z*B*resolvent A z-resolvent H z*D*resolvent H z=
      resolvent A z*(B-D)*resolvent A z+
      (resolvent A z-resolvent H z)*D*resolvent A z+
      resolvent H z*D*(resolvent A z-resolvent H z):=by noncomm_ring
  rw [E]
  have R:=actual_resolvent_difference_bound A H z M
    (isUnit_iff_ne_zero.mpr (GA z hz)) (isUnit_iff_ne_zero.mpr (GH z hz)) (BA z hz) (BH z hz)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact norm_three _ _ _ M ‖B-D‖ M (BA z hz) le_rfl (BA z hz)
  · exact norm_three _ _ _ (M*‖A-H‖*M) ‖D‖ M R le_rfl (BA z hz)
  · exact norm_three _ _ _ M ‖D‖ (M*‖A-H‖*M) (BH z hz) le_rfl R

theorem actual_response_path_continuousAt{X:Type*}[TopologicalSpace X]
    (H D:X→Mat J)(t:X)(CH:ContinuousAt H t)(CD:ContinuousAt D t)
    (c:ℂ)(r:ℝ)(hr:0≤r)(G:contourFree (H t) c r):
    ContinuousAt (fun s=>response (H s) (D s) (H s) c r) t:=by
  obtain ⟨M,hM,BH,V⟩:=actual_uniform_resolvent (H t) c r G
  have D1:=tendsto_iff_norm_sub_tendsto_zero.mp CH.tendsto
  have D2:=tendsto_iff_norm_sub_tendsto_zero.mp CD.tendsto
  have E:Tendsto (fun s=>r*(M*‖D s-D t‖*M+
      (M*‖H s-H t‖*M)*‖D t‖*M+M*‖D t‖*(M*‖H s-H t‖*M))) (𝓝 t) (𝓝 0):=by
    simpa using tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul D2).mul tendsto_const_nhds).add
       ((((tendsto_const_nhds.mul D1).mul tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds)).add
       ((tendsto_const_nhds.mul tendsto_const_nhds).mul
          ((tendsto_const_nhds.mul D1).mul tendsto_const_nhds)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E
    (Eventually.of_forall fun s=>norm_nonneg _) ?_
  filter_upwards [CH.tendsto.eventually V] with s hs
  exact actual_kato_response_variation (H s) (H t) (D s) (D t) c r M hr hs.1 G hs.2 BH

def physicalKato{X:Type*}(H D:X→Mat J)(c:ℂ)(r:ℝ)(s:X):Mat J:=
  kato (projector (H s) c r) (response (H s) (D s) (H s) c r)

theorem actual_physicalKato_continuousAt{X:Type*}[TopologicalSpace X]
    (H D:X→Mat J)(t:X)(CH:ContinuousAt H t)(CD:ContinuousAt D t)
    (c:ℂ)(r:ℝ)(hr:0≤r)(G:contourFree (H t) c r):
    ContinuousAt (physicalKato H D c r) t:=by
  have P:ContinuousAt (fun s=>projector (H s) c r) t:=
    (actual_projector_continuousAt (H t) c r hr G).comp CH
  have Q:=actual_response_path_continuousAt H D t CH CD c r hr G
  exact (Q.mul P).sub (P.mul Q)

#print axioms actual_response_path_continuousAt
#print axioms actual_physicalKato_continuousAt
end AdS5CFT4.SUSY.Riesz
