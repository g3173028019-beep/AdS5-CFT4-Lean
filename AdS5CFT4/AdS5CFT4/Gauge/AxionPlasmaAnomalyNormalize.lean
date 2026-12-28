import AdS5CFT4.Gauge.AxionPlasmaAnomalyVolume
import AdS5CFT4.Moduli.D3Newton
/-! Physical normalization of the selected logarithmic bulk coefficient.
The holographic anomaly convention identifies the remaining local
coefficient of the log cutoff with the Weyl trace; full Hamilton-
Jacobi renormalization and all admissible counterterms are NOT
proved here. Any additional sublinear cutoff remainder is explicitly
harmless for this coefficient. The actual D3 flux/EH Newton relation
is independent of the selected theta-gradient solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Filter Set AdS5CFT4.Gauge.MagneticHot AdS5CFT4.Moduli
open scoped Topology
def logAnomaly(G a:ℝ):ℝ:=a^4/(96*Real.pi*G)
theorem physical_log_density {G a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C):
    Tendsto (fun r=>(onShellBulk m φ a r+8*exp (4*r)+8*(a^2/24)*exp (2*r))/(16*Real.pi*G))
      atTop (𝓝 (logAnomaly G a)):=by
  have T:=(actual_log_density h J S V).div_const (16*Real.pi*G)
  convert T using 1
  unfold logAnomaly
  ring
theorem normalized_D3_anomaly {G a:ℝ}(gp:0<G)(N:ℕ)(Nw:Real.pi/(8*G)=(N:ℝ)^2/4):
    logAnomaly G a=(N:ℝ)^2*a^4/(48*Real.pi^2):=by
  have E:(N:ℝ)^2=(Real.pi/(8*G))*4:=by linarith
  rw [E]
  unfold logAnomaly
  field_simp [gp.ne',Real.pi_ne_zero];ring
theorem actual_D3_anomaly {gs α G10 G r a:ℝ}
    (hg:0<gs)(ha:0<α)(h10:0<G10)(h5:0<G)(hr:0<r)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 ((1:ℝ)^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)(red:EHZeroModeMatches 1 G10 G):
    logAnomaly G a=(N:ℝ)^2*a^4/(48*Real.pi^2):=by
  have E:=D3_five_newton_factor hg ha (by norm_num:0<(1:ℝ)) h10 h5 hr N quantized iib red
  exact normalized_D3_anomaly h5 N (by simpa using E)
theorem sublinear_cutoff_invariance (I C:ℝ→ℝ)(c:ℝ)
    (bulk:Tendsto (fun R=>I R/R) atTop (𝓝 c))(ct:Tendsto (fun R=>C R/R) atTop (𝓝 0)):
    Tendsto (fun R=>(I R+C R)/R) atTop (𝓝 c):=by
  simpa [add_div] using bulk.add ct
#print axioms physical_log_density
#print axioms actual_D3_anomaly
#print axioms sublinear_cutoff_invariance
end AdS5CFT4.Gauge.AxionPlasma
