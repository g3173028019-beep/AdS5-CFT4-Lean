import AdS5CFT4.Moduli.RGFGPWSuperpotential
import AdS5CFT4.Moduli.RGLeighStrasslerField
import AdS5CFT4.Moduli.D3Newton
/-! The two independently computed UV/IR anomaly ratios, with
physical D3 flux normalization tied to the gravitational UV value.
The gauge theory R-anomaly formula and the particular SCFT fixed-point
assignment are separate inputs; no global RG heteroclinic or exact
finite-N gravitational matching is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall
open Real FGPW LeighStrassler
theorem LS_bridge {L G:ℝ}(lp:0<L)(N:ℕ)
    (UVflux:π*L^3/(8*G)=(N:ℝ)^2/4):
    cfun G (-U L xIR yIR/6)=27*(N:ℝ)^2/128 ∧
      aAnomaly ((N:ℝ)^2-1) IRr=27*((N:ℝ)^2-1)/128 ∧
      cfun G (-U L xIR yIR/6)-aAnomaly ((N:ℝ)^2-1) IRr=27/128:=by
  rw [bulk_anomaly_match lp, (radii lp).1, fixed_point_c lp,UVflux,(IR_anomalies _).2.2.1]
  constructor
  · ring
  · constructor <;>ring
theorem LS_D3_flux {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)
    (lp:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (q:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (red:EHZeroModeMatches L G10 G5):
    cfun G5 (-U L xIR yIR/6)=27*(N:ℝ)^2/128 ∧
      cAnomaly ((N:ℝ)^2-1) IRr=27*((N:ℝ)^2-1)/128:=by
  constructor
  · exact (LS_bridge lp N (D3_five_newton_factor hg ha lp h10 h5 hr N q iib red)).1
  · exact (IR_anomalies _).2.2.2
#print axioms LS_bridge
#print axioms LS_D3_flux
end AdS5CFT4.Moduli.RGWall
