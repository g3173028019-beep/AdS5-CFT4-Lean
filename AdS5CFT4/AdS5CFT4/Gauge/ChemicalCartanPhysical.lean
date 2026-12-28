import AdS5CFT4.Gauge.ChemicalCartanQuantum
/-! Explicit boundary jets of the physical annulus. The test waves
extend by zero to H¹ in the plane by standard Sobolev gluing,
which is the only functional-domain input here. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalCartan
open Real
theorem actual_zero_endpoint_jets {R:ℝ}(hR:0<R)(n:ℤ)(θ:ℝ):
    wave R n R θ=0 ∧ wave R n (2*R) θ=0 ∧
    waveR R n R θ=0 ∧ waveR R n (2*R) θ=0:=by
  have D:2*R/R=2:=by field_simp [hR.ne']
  obtain ⟨a,b,c,d⟩:=compact_endpoint_jets
  simp [wave,waveR,radialAmp,radialAmpD,div_self hR.ne',D,a,b,c,d]
theorem actual_physical_grand_unbounded {V g μ:ℝ}(hV:0<V)(hg:0<g)(hμ:μ≠0)(B:ℝ):
    ∃R>0,∃k:ℤ,
      stateNorm R (2*k)=1 ∧ charge R (2*k)=((2*k:ℤ):ℝ) ∧
      (∀r θ,wave R (2*k) r (θ+π)=wave R (2*k) r θ) ∧
      (∀θ,wave R (2*k) R θ=0 ∧ wave R (2*k) (2*R) θ=0 ∧
           waveR R (2*k) R θ=0 ∧ waveR R (2*k) (2*R) θ=0) ∧
      grandEnergy (inertia V g) μ R (2*k)<B:=by
  have hI : 0 < inertia V g:=by unfold inertia;positivity
  obtain ⟨k,h⟩:=actual_Weyl_grand_unbounded hI hμ B
  dsimp at h
  obtain ⟨hr,hn,hq,hw,hb⟩:=h
  exact ⟨trialRadius (2*k),hr,k,hn,hq,hw,actual_zero_endpoint_jets hr _,hb⟩
#print axioms actual_zero_endpoint_jets
#print axioms actual_physical_grand_unbounded
end AdS5CFT4.Gauge.ChemicalCartan
