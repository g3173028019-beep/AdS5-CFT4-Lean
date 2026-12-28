import AdS5CFT4.Localization.NearBPSCuspResponse
/-! True finite-angle weak coefficient from the already proved finite-rank
localized SU circle derivative, at fixed geometric angle.
This does not replace an independent perturbative cross-ray calculation. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.NearBPSCusp
def weakColor(N:ℕ):ℝ:=1-1/(N:ℝ)^2
theorem actual_weak(N:ℕ)(N0:0<N){φ:ℝ}(P:|φ|<π):
    Tendsto (fun lam:ℝ↦H N lam φ/lam) (𝓝[>] 0)
      (𝓝 (weakColor N*φ/(8*π^2))):=by
  have F:=factor_pos P
  have A:Tendsto (fun lam:ℝ↦lam*factor φ) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:ContinuousAt (fun lam:ℝ↦lam*factor φ) 0:=by fun_prop
      simpa using C.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam L
      exact mul_pos L F
  have J:=((weak_responseSU N0).comp A).const_mul (2*φ)
  rw [show 2*φ*((1-1/(N:ℝ)^2)/(16*π^2))=weakColor N*φ/(8*π^2) by unfold weakColor;ring] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with lam L
  change 2*φ*(circleResponse (circleSU N) (lam*factor φ)/(lam*factor φ))=H N lam φ/lam
  unfold H effective
  field_simp [F.ne',show lam≠0 from L.out.ne',pi_ne_zero]
  <;> ring
#print axioms actual_weak
end AdS5CFT4.Localization.NearBPSCusp
