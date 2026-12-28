import AdS5CFT4.SUSY.RieszResponseBound
/-! Actual differentiability of the finite Hermitian cluster contour operator
along a measured Hamiltonian path, valid through internal level crossings.
The norm limit follows from an explicit mixed resolvent remainder, avoiding
both moving eigenvectors and differentiating an improper integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_projector_continuousAt(H:Mat J)(c:ℂ)(r:ℝ)(hr:0≤r)
    (GH:contourFree H c r):ContinuousAt (fun A=>projector A c r) H:=by
  obtain ⟨M,hM,BH,Q⟩:=actual_uniform_resolvent H c r GH
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have D:Tendsto (fun A:Mat J=>‖A-H‖) (𝓝 H) (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  have E:Tendsto (fun A:Mat J=>r*(M*‖A-H‖*M)) (𝓝 H) (𝓝 0):=by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul D).mul tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E
    (Eventually.of_forall fun A=>norm_nonneg (projector A c r-projector H c r))
    (Q.mono fun A hA=>actual_projector_lipschitz A H c r M hr hM.le hA.1 GH hA.2 BH)

lemma actual_projector_slope(H:ℝ→Mat J)(t₀ t:ℝ)(c:ℂ)(r:ℝ)(hr:0≤r)
    (G₀:contourFree (H t₀) c r)(G:contourFree (H t) c r):
    slope (fun x=>projector (H x) c r) t₀ t=
      response (H t) (slope H t₀ t) (H t₀) c r:=by
  rw [slope_def_module,slope_def_module,actual_difference _ _ c r hr G G₀,response_smul]

theorem actual_projector_derivative(H:ℝ→Mat J)(t₀:ℝ)(D:Mat J)
    (dH:HasDerivAt H D t₀)(c:ℂ)(r:ℝ)(hr:0≤r)
    (G₀:contourFree (H t₀) c r):
    HasDerivAt (fun x=>projector (H x) c r) (response (H t₀) D (H t₀) c r) t₀:=by
  obtain ⟨M,hM,BH,Q⟩:=actual_uniform_resolvent (H t₀) c r G₀
  have TH:Tendsto H (𝓝[≠] t₀) (𝓝 (H t₀)):=
    dH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have TS:=dH.tendsto_slope
  have D1:=tendsto_iff_norm_sub_tendsto_zero.mp TH
  have D2:=tendsto_iff_norm_sub_tendsto_zero.mp TS
  have V:=TH.eventually Q
  have E:Tendsto (fun t:ℝ=>r*(M*‖slope H t₀ t-D‖*M+
      (M*‖H t-H t₀‖*M)*‖D‖*M)) (𝓝[≠] t₀) (𝓝 0):=by
    simpa using tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul D2).mul tendsto_const_nhds).add
       ((((tendsto_const_nhds.mul D1).mul tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E
    (Eventually.of_forall fun t=>norm_nonneg _) ?_
  filter_upwards [V] with t ht
  rw [actual_projector_slope H t₀ t c r hr G₀ ht.1]
  exact actual_response_remainder (H t) (H t₀) (slope H t₀ t) D c r M hr ht.1 G₀ ht.2 BH

theorem actual_marginal_projector(H:ℝ→Mat J)(t₀:ℝ)(C:Mat J)
    (dH:HasDerivAt H ((-(2*Real.pi^2):ℝ) • C) t₀)
    (c:ℂ)(r:ℝ)(hr:0≤r)(G₀:contourFree (H t₀) c r):
    HasDerivAt (fun t=>projector (H t) c r)
      ((-(2*Real.pi^2):ℝ) • response (H t₀) C (H t₀) c r) t₀:=by
  have E:=actual_projector_derivative H t₀ _ dH c r hr G₀
  rw [response_smul] at E
  exact E

#print axioms actual_projector_continuousAt
#print axioms actual_projector_derivative
#print axioms actual_marginal_projector
end AdS5CFT4.SUSY.Riesz
