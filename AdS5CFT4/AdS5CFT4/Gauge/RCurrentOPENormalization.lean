import AdS5CFT4.Gauge.RCurrentOPETemporal
import AdS5CFT4.Protected.KKVectorSourceUnit
import AdS5CFT4.Moduli.D3BlackThermal
/-! Physical D3 absolute coefficient through the independent
unit angular Killing gauge source. The source's Euclidean temporal
component is A_τ, so signs refer to the Euclidean quadratic action.
The sole thermal readout is the *first metric tangent*, with
the on-shell profile stationarity/cutoff qualifications already exposed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Protected.KK.RVector

theorem true_deformation_temperature {L H:ℝ}(hl:0<L)(hh:0<H):
    H^4/L^8=(Real.pi*hawkingT L H)^4:=by
  unfold hawkingT
  field_simp [hl.ne',Real.pi_ne_zero] <;>ring

theorem selected_source_norm {gs α L G10 G R g:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)
    (ht:0<G10)(hG:0<G)(hr:0<R)(N:ℕ)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) R=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:Moduli.EHZeroModeMatches L G10 G)
    (kinetic:L/g^2=inverseCoupling L G):
    L/g^2=(N:ℝ)^2/(8*Real.pi^2):=by
  rw [kinetic,(physical_source hg ha hl ht hG hr N flux iib red).1]

theorem absolute_thermal_tangents {gs α L G10 G R g H q:ℝ}
    (hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)(hG:0<G)(hr:0<R)(hh:0<H)(hq:0<q)(N:ℕ)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) R=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:Moduli.EHZeroModeMatches L G10 G)
    (kinetic:L/g^2=inverseCoupling L G):
    tangentResponse L g q*(H^4/L^8)= -(2*Real.pi^2*(N:ℝ)^2*(hawkingT L H)^4)/(15*q^2) ∧
    temporalResponse L g q*(H^4/L^8)= (Real.pi^2*(N:ℝ)^2*(hawkingT L H)^4)/(5*q^2):=by
  have K:=selected_source_norm hg ha hl ht hG hr N flux iib red kinetic
  rw [(true_tangent_action (L:=L) (g:=g) hq).2,(true_temporal_response (L:=L) (g:=g) hq).2,K,
    true_deformation_temperature hl hh]
  constructor <;>field_simp [Real.pi_ne_zero,hq.ne'] <;>ring
#print axioms selected_source_norm
#print axioms true_deformation_temperature
#print axioms absolute_thermal_tangents
end AdS5CFT4.Gauge.RCurrentOPE
