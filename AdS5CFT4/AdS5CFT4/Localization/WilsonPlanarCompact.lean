import AdS5CFT4.Localization.WilsonPlanarNegative
import AdS5CFT4.Localization.WilsonSignedBessel
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
/-! Local uniform convergence on all signed real couplings follows
from the genuinely moving parameter result, then uniform convergence
on every compact interval. -/
noncomputable section
open Filter Set Real
open scoped Topology Uniformity
namespace AdS5CFT4.Localization.WilsonZeros

theorem signed_locally_uniform:TendstoLocallyUniformly scaledPolynomial besselRatio atTop:=by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have A:Tendsto (fun y:ℕ×ℝ=>y.1) (atTop ×ˢ 𝓝 x) atTop:=tendsto_fst
  have B:Tendsto (fun y:ℕ×ℝ=>y.2) (atTop ×ˢ 𝓝 x) (𝓝 x):=tendsto_snd
  have P:=signed_moving A B
  have F: Tendsto (fun y:ℕ×ℝ=>besselRatio y.2) (atTop ×ˢ 𝓝 x) (𝓝 (besselRatio x)):=
    (continuous_signed_bessel.tendsto x).comp B
  exact (F.prodMk_nhds P).mono_right (nhds_le_uniformity _)

theorem signed_compact{K:Set ℝ}(H:IsCompact K):TendstoUniformlyOn scaledPolynomial besselRatio atTop K:=by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact H).mp
  exact ((tendstoLocallyUniformlyOn_univ).mpr signed_locally_uniform).mono (subset_univ K)

#print axioms signed_compact
end AdS5CFT4.Localization.WilsonZeros
