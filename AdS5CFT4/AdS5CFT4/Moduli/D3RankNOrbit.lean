import AdS5CFT4.Moduli.D3NewtonProbes

/-! Finite-rank tomography in its physical normalization: observations
up to degree N on the real exterior sphere, or a (2N+1)-point null
polarization laboratory of single traces, both suffice. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
variable {N:ℕ} {X Y:Scalars N} {x y:Positions N}
theorem rankN_traces {g:ℝ} (hg:g≠0) (hX:HermitianScalars X)(hY:HermitianScalars Y)
    (vX:scalarPotential g X=0)(vY:scalarPotential g Y=0):
    GaugeEquivalent X Y ↔ ∀t:ℕ,t≤2*N→∀k≤N,vev (curve t) X k=vev (curve t) Y k :=by
  constructor
  · exact fun h t _ k _↦gauge_vev h _ _
  · intro obs
    obtain ⟨x,dx⟩:=scalarVacuum_diagonalizable hX hg vX
    obtain ⟨y,dy⟩:=scalarVacuum_diagonalizable hY hg vY
    apply dx.trans; refine GaugeEquivalent.trans ((ordered_positions_gauge_iff x y).mpr ?_) dy.symm
    apply rank_N_probes; intro t ht k hk
    simpa [gauge_vev dx,gauge_vev dy,diagonal_vev] using obs t ht k hk

theorem rankN_angles {g gs α:ℝ} (hg:g≠0)(hs:0<gs)(ha:0<α)
    (hX:HermitianScalars X)(hY:HermitianScalars Y)(vX:scalarPotential g X=0)(vY:scalarPotential g Y=0)
    (dx:GaugeEquivalent X (diagonalScalars x))(dy:GaugeEquivalent Y (diagonalScalars y)):
    GaugeEquivalent X Y ↔ ∀k≤N,∀o:FiveSphere,
      bulkMoment gs α x (realDirection o) k=bulkMoment gs α y (realDirection o) k :=by
  constructor
  · intro eq k _ o
    obtain ⟨σ,h⟩:=(ordered_positions_gauge_iff x y).mp (dx.symm.trans (eq.trans dy))
    exact reindex gs α σ h _ _
  · intro obs;apply (rankN_traces hg hX hY vX vY).mpr;intro t _ k hk
    have e:=Angular.continue_from_angles _ _ _ _ k (obs k hk) (curve t)
    rw [finite_N_harmonic_trace gs α _ (curve_null _) k X x dx,
      finite_N_harmonic_trace gs α _ (curve_null _) k Y y dy] at e
    exact mul_left_cancel₀ (scale_nonzero hs ha k) e

#print axioms rankN_angles
end AdS5CFT4.Moduli.Multipoles.Tomography
