import AdS5CFT4.SUSY.RieszLocalContour
/-! Quantitative compact-contour control, avoiding any interchange of
the contour with a moving diagonalizing frame or normed inverse
near a pole. A common finite resolvent bound persists locally. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_uniform_resolvent(H:Mat J)(c:ℂ)(r:ℝ)(GH:contourFree H c r):
    ∃M:ℝ,0<M ∧ (∀z∈sphere c r,‖resolvent H z‖≤M) ∧
      ∀ᶠ A in 𝓝 H,contourFree A c r ∧ ∀z∈sphere c r,‖resolvent A z‖≤M:=by
  obtain ⟨B,hB⟩:BddAbove ((fun z=>‖resolvent H z‖) '' sphere c r):=
    (isCompact_sphere c r).bddAbove_image (resolvent_contOn H c r GH).norm
  let M:=max B 0+1
  refine ⟨M,by dsimp [M];positivity,?_,?_⟩
  · intro z hz
    have P:=hB (mem_image_of_mem _ hz)
    dsimp [M]
    linarith [le_max_left B 0]
  · have E:∀ᶠ A in 𝓝 H,∀z∈sphere c r,‖resolvent A z‖≤M:=by
      apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
      intro z hz
      have D:ContinuousAt (fun p:Mat J × ℂ=>resolvent p.1 p.2) (H,z):=by
        apply continuousAt_shift_inv
        · exact ((continuous_snd.smul continuous_const).sub continuous_fst).continuousAt
        · exact GH z hz
      have Q:‖resolvent H z‖<M:=by
        have P:=hB (mem_image_of_mem _ hz)
        dsimp [M]
        linarith [le_max_left B 0]
      exact (D.norm.tendsto.eventually (Iio_mem_nhds Q)).mono fun _ W=>W.le
    filter_upwards [(free_open c r).mem_nhds GH,E] with A hA hE
    exact ⟨hA,hE⟩

lemma response_integrable(H B K:Mat J)(c:ℂ)(r:ℝ)(hr:0≤r)
    (GH:contourFree H c r)(GK:contourFree K c r):
    CircleIntegrable (fun z=>resolvent H z*B*resolvent K z) c r:=
  (((resolvent_contOn H c r GH).mul continuousOn_const).mul
    (resolvent_contOn K c r GK)).circleIntegrable hr

theorem actual_response_bound(H B K:Mat J)(c:ℂ)(r M N:ℝ)(hr:0≤r)
    (HM:∀z∈sphere c r,‖resolvent H z‖≤M)
    (KN:∀z∈sphere c r,‖resolvent K z‖≤N)(hM:0≤M)(hN:0≤N):
    ‖response H B K c r‖≤r*(M*‖B‖*N):=by
  unfold response normalizer
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr
  intro z hz
  calc
    _≤‖resolvent H z*B‖*‖resolvent K z‖:=norm_mul_le _ _
    _≤(‖resolvent H z‖*‖B‖)*‖resolvent K z‖:=by
      gcongr;exact norm_mul_le _ _
    _≤_:=by gcongr;exact HM z hz;exact KN z hz

#print axioms actual_uniform_resolvent
#print axioms actual_response_bound
end AdS5CFT4.SUSY.Riesz
