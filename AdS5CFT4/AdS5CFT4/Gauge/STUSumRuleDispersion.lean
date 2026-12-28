import AdS5CFT4.Gauge.STUSumRuleCoefficient
import AdS5CFT4.Gauge.ShearSpectralCausal
/-! Independent physical finite subtraction is now connected to the
previously proved causal Abel identity. The matched full high-frequency
ingoing solution and causal common Fourier/Laplace representation are
explicit hypotheses, not deduced from the local FG/Born calculation.
The sign convention rho=Im GR matches the neutral code and paper. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.ShearSpectral
open scoped Topology
def Abel(rho:ℝ→ℝ)(q:ℝ):ℝ:=2/π*∫ω in Ioi (0:ℝ),Causal.damp (1/q) ω*rho ω/ω
theorem physical_Abel {Q:Charge}{G h:ℝ}(gp:0<G)
    (rho thermal:ℝ→ℝ)(static:ℝ)
    (static_actual:thermal 0=static)
    (UV:Tendsto thermal atTop (𝓝 (static+common 1 G*finiteUV Q (horizonM Q h))))
    {k:ℝ→ℝ}(K:Causal.Kernel k){contact:ℝ}
    (E:∀q≥0,Causal.eucl k contact q=thermal q)
    (S:∀ω>0,Causal.rho k ω=rho ω):
    Tendsto (Abel rho) atTop
      (𝓝 (2/5*(common 1 G*stateEnergy Q 1 h)-spread Q/(240*π*G))):=by
  have C: Tendsto thermal atTop (𝓝 contact):=by
    apply (Causal.laplace_infty K contact).1.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    exact E q hq
  have H:=tendsto_nhds_unique C UV
  have W:=E 0 le_rfl
  rw [(Causal.laplace_infty K contact).2,static_actual,H] at W
  have L:-(∫t,k t ∂Causal.μ)=common 1 G*finiteUV Q (horizonM Q h):=by linarith
  have Y:=Causal.abel_limit K
  rw [L,actual_finite_charge_correction gp] at Y
  apply Y.congr
  intro q
  unfold Abel Causal.damped
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hp
  rw [S ω hp]
#print axioms physical_Abel
end AdS5CFT4.Gauge.STUSumRule
