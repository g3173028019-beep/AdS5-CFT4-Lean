import AdS5CFT4.Moduli.D3MultiScalarLocalBound
/-! The punctures have genuine accumulating regular approaches:
the removal of finitely many points from six-dimensional
Euclidean space leaves a dense regular domain. Independent
finite limits at each centre are therefore necessarily the
same value, not a vacuous limit along a bottom filter. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Filter Set
open scoped Topology

theorem regular_dense {K:ℕ}(P:Fin K→D3Transverse):Dense (regular P):=by
  simpa [regular,Set.sdiff_eq_compl_inter] using (dense_univ.sdiff_finite (finite_range P))

theorem regular_tip_neBot {K:ℕ}(P:Fin K→D3Transverse)(j:Fin K):
    NeBot (𝓝[regular P] (P j)):=
  mem_closure_iff_nhdsWithin_neBot.mp (regular_dense P (P j))

theorem no_independent_tip_constants {K:ℕ}(P:Fin K→D3Transverse)(f:D3Transverse→ℝ)(c:ℝ)
    (same:∀y∈regular P,f y=c)(tipValue:Fin K→ℝ)
    (limits:∀j,Tendsto f (𝓝[regular P] (P j)) (𝓝 (tipValue j))):
    ∀j,tipValue j=c:=by
  intro j
  haveI:=regular_tip_neBot P j
  exact tendsto_nhds_unique (limits j) (same_all_throat_limits P f c same j)

#print axioms regular_dense
#print axioms regular_tip_neBot
#print axioms no_independent_tip_constants
end AdS5CFT4.Moduli.Multi.StaticScalar
