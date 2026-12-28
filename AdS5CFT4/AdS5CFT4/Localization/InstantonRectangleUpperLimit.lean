import AdS5CFT4.Localization.InstantonRectangleLocalPole
/-! # Actual simple-pole coefficient of the literal rectangle grid
The conditional grid equality on the whole punctured
neighbourhood and continuous removed integrand are already
independently verified. This connects them as a genuine limit.
-/
noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.InstantonRectangle
theorem original_pole_limit(p q:ℕ)(P:0 < p)(Q:0 < q)(d:ℝ)(D:d≠0):
    Tendsto (fun v:ℂ↦(v-Complex.I)*gridIntegrand p q v (v+d))
      (𝓝[≠] Complex.I) (𝓝 (localRemoved p q Complex.I (Complex.I+d))):=by
  have B:0 < (p:ℝ):=by exact_mod_cast P
  have C:0 < (q:ℝ):=by exact_mod_cast Q
  have T:Tendsto (fun v:ℂ↦localRemoved p q v (v+d)) (𝓝[≠] Complex.I)
      (𝓝 (localRemoved p q Complex.I (Complex.I+d))):=
    (removed_continuous p q d B C D).tendsto.mono_left nhdsWithin_le_nhds
  exact T.congr' (original_cancel_eventually p q d D).symm
#print axioms original_pole_limit
end AdS5CFT4.Localization.InstantonRectangle
