import AdS5CFT4.Moduli.RenyiRebuiltThermal
import AdS5CFT4.Moduli.RenyiRebuiltVariance
import AdS5CFT4.Moduli.D3BallLog
/-! Restore physical ball cutoff and independent stress-derived twist
response. Ordinary replica map and the conformal stress transformation
are inputs; the real separated covariance is not replaced by bulk area. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Filter Set AdS5CFT4.Moduli
open scoped Topology
def replicaBall(L G R q t:ℝ):ℝ:=ratio q*RTballCutoff L G R t
theorem replica_log {L G R:ℝ}(LP:0<L)(RP:0<R)(q:ℝ):
    Tendsto (fun t=>replicaBall L G R q t-ratio q*(π*L^3/G)/(2*t^2)-ratio q*(π*L^3/(2*G))*log t) (𝓝[>] 0)
      (𝓝 (ratio q*(π*L^3/G)*(-1/4-log 2/2))):=by
  have h:=(RTball_universal_log (G5:=G) LP RP).const_mul (ratio q)
  convert h using 2
  · unfold replicaBall;ring
  · ring
theorem replica_flux_log {gs α L G10 G5 R r:ℝ}(hg:0<gs)(hα:0<α)
    (hL:0<L)(h10:0<G10)(h5:0<G5)(hR:0<R)(hr:0<r)(N:ℕ)(q:ℝ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(reduced:EHZeroModeMatches L G10 G5):
    Tendsto (fun t=>replicaBall L G5 R q t-ratio q*(N:ℝ)^2/t^2-ratio q*(N:ℝ)^2*log t) (𝓝[>] 0)
      (𝓝 (-(ratio q)*(N:ℝ)^2*(1/2+log 2))):=by
  have a:=(D3_RTball_log_charge hg hα hL h10 h5 hR hr N quantized iib reduced).const_mul (ratio q)
  convert a using 2
  · unfold replicaBall;ring
  · ring
def outsideConformal(d:ℝ):ℝ:=(d^2-1)/2
theorem twist_slope {d:ℝ}(dp:1<d)(C:ℝ):
    2*π/3*(outsideConformal d)^4*ballRead C d=π^3*C/60:=by
  rw [exterior_observable dp C,outsideConformal]
  field_simp [show d^2-1≠0 by nlinarith] <;>ring
theorem capacity_stress_bridge {L G C:ℝ}(g:G≠0)(dic:C=5*L^3/(π^3*G)):
    π^4*C/10=π*L^3/(2*G) ∧ π^3*C/60=L^3/(12*G):=by
  rw [dic];constructor <;>field_simp [pi_ne_zero,g] <;>ring
#print axioms replica_flux_log
#print axioms twist_slope
#print axioms capacity_stress_bridge
end AdS5CFT4.Moduli.RenyiRebuilt
