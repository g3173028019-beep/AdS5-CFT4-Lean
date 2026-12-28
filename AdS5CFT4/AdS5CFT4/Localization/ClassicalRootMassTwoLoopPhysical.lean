import AdS5CFT4.Localization.ClassicalRootMassTwoLoop
/-! # Two-loop divided difference in the original gauge coupling -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel
theorem physical_two_loop(N k:ℕ)(K:k≤2)(N0:0<N)(h:0<hEff N k):
    Tendsto (fun g:ℝ↦(G N k (coupling N k g)-
      (3/2)*colorDim N (parity k)*moment 3*aGauge N k g)/(aGauge N k g)^2)
      (𝓝[≠] 0) (𝓝 (-(75/8)*colorDim N (parity k)*moment 5)):=by
  have T:Tendsto (coupling N k) (𝓝[≠] 0) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (coupling N k):=by unfold coupling;fun_prop
      have H:coupling N k 0=0:=by simp [coupling]
      simpa only [H] using (C.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with g hg
      change g≠0 at hg
      exact div_ne_zero (mul_ne_zero (scale_pos N k).ne' hg) (by positivity)
  apply ((two_loop N k K N0 h).comp T).congr
  intro g
  simp only [Function.comp_apply]
  rw [coupling_normalization N k K,actual_root_second N k K,←coupling_normalization N k K]
  ring
#print axioms physical_two_loop
end AdS5CFT4.Localization.ClassicalRootMass
