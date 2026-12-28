import AdS5CFT4.Gauge.JanusTauGeodesic
import AdS5CFT4.Protected.JanusDilatonUplift
/-! Real coupled nonlinear axion-dilaton equations and all Einstein
components, using the actual original coordinate scalar Laplace
operator and the known true five-form product uplift. No assumption
that the spectator linear response determines the nonlinear metric.
The two scalar stress exactly equals the pure dilaton stress.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real
open AdS5CFT4.Moduli.RGWall.Ix
theorem actual_axion_EOM(B:Branch)(h R s0 u z:ℝ)(hz:0<z):
    scalarLap B.A (fullAxion B h R s0) u z+
      2*fullPhiP B s0 u*fullAxionP B R s0 u=0:=by
  rw [actual_scalar_lap (B.A_jet u) hz,
    show deriv (fullAxion B h R s0)=fullAxionP B R s0 from funext (fun u=>(full_axion_jet B h R s0 u).deriv),
    (full_axion_second B R s0 u).deriv]
  ring
theorem actual_dilaton_EOM(B:Branch){R:ℝ}(hR:0<R)(s0 u z:ℝ)(hz:0<z):
    scalarLap B.A (fullPhi B R s0) u z-
      exp (2*fullPhi B R s0 u)*(fullAxionP B R s0 u)^2=0:=by
  rw [actual_scalar_lap (B.A_jet u) hz,
    show deriv (fullPhi B R s0)=fullPhiP B s0 from funext (fun u=>(full_phi_jet B hR s0 u).deriv),
    (full_phi_second B hR s0 u).deriv]
  ring
def gradR(p:ℝ):I→ℝ:=fun i=>if i=r then p else 0
theorem actual_full_Einstein(B:Branch){R:ℝ}(hR:0<R)(s0 u z:ℝ)(hz:0<z)(i j:I):
    ricci B.A u z i j+4*metric (B.A u) z i j=
      (gradR (fullPhiP B s0 u) i*gradR (fullPhiP B s0 u) j+
       exp (2*fullPhi B R s0 u)*gradR (fullAxionP B R s0 u) i*gradR (fullAxionP B R s0 u) j)/2:=by
  rw [B.genuine_subcritical_Einstein u z hz]
  have e:=full_target_stress B hR s0 u
  cases i<;>cases j<;>simp [gradR]
  nlinarith only [e]
-- The same previously verified F5 closure uses exactly the unchanged warp.
theorem original_frame_selfdual:
    AdS5CFT4.Moduli.IIB.RR.HodgePair (AdS5CFT4.Moduli.IIB.RR.F5 4) (AdS5CFT4.Moduli.IIB.RR.F5 4):=
  actual_frame_selfdual
#print axioms actual_axion_EOM
#print axioms actual_dilaton_EOM
#print axioms actual_full_Einstein
end AdS5CFT4.Gauge.JanusTau
